#!/usr/bin/env python3
"""Fetch intraday Fuji/Sakura sales from iikoChain API (read-only) and live
in-progress delivery orders from PostgreSQL fuji_new (public.deliveries, read-only),
encrypt payload with AES-256-GCM, and emit a self-contained password-protected
one-page HTML pulse report for GitHub Pages.

SECURITY: This script runs in a PUBLIC GitHub repository.
Never print revenue amounts, average checks, department names, order counts,
passwords, hashes, or session keys to stdout/stderr.
"""

from __future__ import annotations

import argparse
import base64
import datetime as dt
import hashlib
import hmac
import json
import os
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from collections import defaultdict
from decimal import Decimal
from pathlib import Path
from zoneinfo import ZoneInfo

from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from cryptography.hazmat.primitives.kdf.pbkdf2 import PBKDF2HMAC

TEMPLATE_VERSION = "fuji-pulse-enc-v3"
PBKDF2_ITERATIONS = 600_000
SAMARA_TZ = ZoneInfo("Europe/Samara")
MIN_REFRESH_INTERVAL_SEC = 240  # 4 minutes guard against burst triggers

# Operational day 30-min slot ordering: 09:00..23:30, then 00:00..08:30 (48 slots)
OP_SLOT_ORDER = [
    f"{h:02d}:{m:02d}"
    for h in list(range(9, 24)) + list(range(0, 9))
    for m in (0, 30)
]
OP_SLOT_INDEX = {s: i for i, s in enumerate(OP_SLOT_ORDER)}

# Canonical code relocations (old -> current physical point code)
CODE_REMAP = {
    "41": "58",   # Димитрова, 131
    "46": "59",   # Осетинская, 12
    "26": "54",   # Молодогвардейская, 135
    "28": "55",   # Д. Донского, 12
}

# Canonical physical restaurant titles (23 points, shared between Fuji + Sakura)
POINT_TITLES = {
    "1": "Димитрова, 110",
    "6": "Революционная, 70",
    "21": "6-я просека, 163",
    "23": "Долотный, 9",
    "24": "Новокуйбышевск, Дзержинского 29",
    "27": "Ленинградская, 60",
    "29": "Крутые Ключи",
    "30": "Николаевский, 38",
    "31": "Коммунистическая, 27",
    "34": "Физкультурная, 98",
    "36": "Тольятти, Автостроителей 56",
    "37": "Тольятти, Карла Маркса 76",
    "42": "Сергея Лазо, 24",
    "47": "Лукачёва, 6",
    "48": "Стара-Загора, 60",
    "49": "Дыбенко, 120А",
    "52": "Стара-Загора, 124А",
    "54": "Молодогвардейская, 135",
    "55": "Д. Донского, 12",
    "57": "Тольятти, Льва Яшина 16",
    "58": "Димитрова, 131",
    "59": "Осетинская, 12",
    "2": "Ново-Садовая, 24",
}

# Explicit UUID overrides for relocated deliveries.organization_id
DELIVERY_ORG_TO_CODE = {
    "8a28b31d-d6bc-4fc7-b77d-95b502552d13": "58",  # Димитрова, 131 (new)
    "a32c40bc-2e47-4c78-88ff-5f86a35bb4c5": "58",  # Димитрова, 131 (old)
    "657346b5-3d85-458e-a086-b6e9979339f1": "59",  # Осетинская, 12 (new)
    "bc9016eb-7c02-46ed-9670-fbc21c4c3c8c": "59",  # Осетинская, 12 (old)
}

# Fallback name substring matching (Sakura + known Fuji renames)
NAME_HINTS = [
    ("осетинск", "59"),
    ("димитр", "131", "58"),
    ("димитр", "110", "1"),
    ("просек", "21"),
    ("новокуйб", "24"),
    ("дзержинск", "24"),
    ("ленинград", "27"),
    ("коммунист", "31"),
    ("124", "52"),
    ("стара загора 60", "48"),
    ("стара-загора 60", "48"),
    ("стара загора, 60", "48"),
    ("дыбенко", "49"),
    ("физкультур", "34"),
    ("революц", "6"),
    ("крутые ключи", "29"),
    ("долотн", "23"),
    ("николаевск", "30"),
    ("донского", "55"),
    ("молодогв", "54"),
    ("ново-сад", "2"),
    ("лукачев", "47"),
    ("лукачёв", "47"),
    ("лазо", "42"),
    ("автостроит", "36"),
    ("карла маркса", "37"),
    ("льва яшина", "57"),
]

# In-progress delivery status grouping
STAGE_MAP = {
    "NaN": "kitchen",
    "Unconfirmed": "kitchen",
    "WaitCooking": "kitchen",
    "ReadyForCooking": "kitchen",
    "CookingStarted": "kitchen",
    "CookingCompleted": "kitchen",
    "Waiting": "waiting",
    "OnWay": "onway",
    "OnWayCourier": "onway",
    "CourierNearby": "onway",
    "Delivered": "delivered",
}

IN_WORK_SQL = """
SELECT d.organization_id::text,
       coalesce(dep.code, '') AS dep_code,
       coalesce(dep.name, '') AS dep_name,
       d.order_status::text AS status,
       coalesce(d.order_type, '') AS order_type,
       count(*)::int AS cnt,
       round(sum(coalesce(d.sum, 0)), 2) AS sum_rub
FROM public.deliveries d
LEFT JOIN public.departments dep
  ON dep.uuid = d.organization_id OR dep.dm_id = d.organization_id
WHERE d.order_status IN (
    'NaN'::deliveryorderstatus,
    'Unconfirmed'::deliveryorderstatus,
    'WaitCooking'::deliveryorderstatus,
    'ReadyForCooking'::deliveryorderstatus,
    'CookingStarted'::deliveryorderstatus,
    'CookingCompleted'::deliveryorderstatus,
    'Waiting'::deliveryorderstatus,
    'OnWay'::deliveryorderstatus,
    'OnWayCourier'::deliveryorderstatus,
    'CourierNearby'::deliveryorderstatus,
    'Delivered'::deliveryorderstatus
)
  AND d.closed IS NULL
  AND d.created_no_tz >= (
      CASE WHEN EXTRACT(HOUR FROM (now() AT TIME ZONE 'Europe/Samara')) < 6
           THEN ((now() AT TIME ZONE 'Europe/Samara')::date - INTERVAL '1 day') + INTERVAL '6 hours'
           ELSE (now() AT TIME ZONE 'Europe/Samara')::date + INTERVAL '6 hours'
      END
  )
GROUP BY 1, 2, 3, 4, 5;
""".strip()


def require_env(name: str) -> str:
    val = os.environ.get(name, "").strip()
    if not val:
        raise RuntimeError(f"Missing required environment variable: {name}")
    return val


def _redact(text: str, secrets: tuple[str, ...]) -> str:
    for s in secrets:
        if s:
            text = text.replace(s, "[redacted]")
    return re.sub(r"\s+", " ", text)[:200]


def resolve_iiko_env(prefix: str) -> tuple[str, str, str] | None:
    url = os.environ.get(f"{prefix}_URL", "").strip().rstrip("/")
    login = os.environ.get(f"{prefix}_LOGIN", "").strip()
    pass_sha1 = os.environ.get(f"{prefix}_PASS_SHA1", "").strip().lower()
    password = os.environ.get(f"{prefix}_PASSWORD", "").strip()
    if not url or not login:
        return None
    if re.fullmatch(r"[0-9a-f]{40}", pass_sha1):
        sha1 = pass_sha1
    elif password:
        sha1 = hashlib.sha1(password.encode("utf-8")).hexdigest()
    else:
        return None
    return url, login, sha1


def normalize_code(raw_code: str) -> str:
    s = (raw_code or "").strip()
    if not s:
        return ""
    if s.isdigit():
        s = s.lstrip("0") or "0"
    return CODE_REMAP.get(s, s)


def resolve_point(contour: str, dept_name: str, dept_code: str = "", org_uuid: str = "") -> tuple[str, str]:
    """Return canonical (point_key, clean_point_title) merging Fuji + Sakura at the same restaurant."""
    if org_uuid:
        mapped = DELIVERY_ORG_TO_CODE.get(org_uuid.strip().lower())
        if mapped:
            return mapped, POINT_TITLES.get(mapped, dept_name or f"Точка {mapped}")

    code = normalize_code(dept_code)
    if code in POINT_TITLES:
        return code, POINT_TITLES[code]

    low = (dept_name or "").lower().replace("ё", "е")
    for hint in NAME_HINTS:
        if len(hint) == 3:
            p1, p2, target = hint
            if p1 in low and p2 in low:
                return target, POINT_TITLES.get(target, dept_name)
        else:
            p1, target = hint
            if p1 in low:
                return target, POINT_TITLES.get(target, dept_name)

    if code:
        return code, POINT_TITLES.get(code, dept_name or f"Точка {code}")
    clean = (dept_name or "").strip() or "(без точки)"
    return f"raw:{clean.lower()}", clean


def normalize_hour(val) -> str:
    if val is None:
        return ""
    s = str(val).strip()
    if not s or s.lower() in ("none", "null", "(empty)", "(пусто)"):
        return ""
    m = re.match(r"^(\d{1,2})", s)
    if not m:
        return ""
    h = int(m.group(1))
    if 0 <= h <= 23:
        return f"{h:02d}"
    return ""


def normalize_half_hour(min15_val, hour_val=None) -> str:
    """Convert iiko CloseTime.Minutes15 string to HH:00 or HH:30."""
    if min15_val is not None:
        s = str(min15_val).strip()
        if s and s.lower() not in ("none", "null", "(empty)", "(пусто)"):
            m = re.search(r"(\d{1,2}):(\d{2})", s)
            if m:
                h, mm = int(m.group(1)), int(m.group(2))
                if 0 <= h <= 23 and 0 <= mm <= 59:
                    return f"{h:02d}:{'00' if mm < 30 else '30'}"
    h_str = normalize_hour(hour_val)
    return f"{h_str}:00" if h_str else ""


def is_storned_value(val) -> bool:
    if val is None:
        return False
    return str(val).strip().upper() in ("TRUE", "YES", "1", "ДА")


def map_channel(order_type: str) -> str:
    s = (order_type or "").strip()
    sl = s.lower()
    if s in ("Доставка курьером", "Предзаказ Доставка") or "доставк" in sl:
        return "Доставка"
    if s in ("Самовывоз", "Предзаказ Самовывоз", "Фаст Фуд Фуджи") or "самовывоз" in sl or "фаст" in sl:
        return "Самовывоз"
    return "Зал"


def map_pay_group(pay_combo: str) -> str:
    raw = (pay_combo or "").strip()
    if not raw or raw.lower() in ("none", "null", "(нет)"):
        return "Не указано"
    low = raw.lower()
    has_cash = "налич" in low or "cash" in low
    has_noncash = any(
        w in low
        for w in (
            "карт", "card", "безнал", "онлайн", "online", "сбп", "qr", "эквайр",
            "перевод", "сайт", "приложен", "сертификат", "бонус", "сбер",
            "тиньк", "альфа", "оплат", "терминал",
        )
    )
    if has_cash and has_noncash:
        return "Смешанная"
    if has_cash:
        return "Наличные"
    return "Безналичные"


def _urlopen_with_retry(req_factory, timeout: int, retries: int = 3, delays: tuple[int, ...] = (3, 8)) -> bytes:
    """Open URL with retries on transient network timeouts/errors and HTTP 502/503/504."""
    last_exc: Exception | None = None
    for attempt in range(retries):
        try:
            with urllib.request.urlopen(req_factory(), timeout=timeout) as resp:
                return resp.read()
        except urllib.error.HTTPError as exc:
            if exc.code in (502, 503, 504) and attempt < retries - 1:
                last_exc = exc
                time.sleep(delays[min(attempt, len(delays) - 1)])
                continue
            raise
        except (TimeoutError, urllib.error.URLError, OSError) as exc:
            last_exc = exc
            if attempt < retries - 1:
                time.sleep(delays[min(attempt, len(delays) - 1)])
                continue
            raise
    if last_exc is not None:
        raise last_exc
    raise RuntimeError("urlopen retry exhausted")


def _post_olap_once(base_url: str, key: str, olap_cfg: dict) -> dict:
    olap_url = f"{base_url}/resto/api/v2/reports/olap?{urllib.parse.urlencode({'key': key})}"
    body_bytes = json.dumps(olap_cfg).encode("utf-8")

    def make_req():
        return urllib.request.Request(
            olap_url,
            data=body_bytes,
            headers={"Content-Type": "application/json", "Accept": "application/json"},
            method="POST",
        )

    raw_bytes = _urlopen_with_retry(make_req, timeout=90)
    return json.loads(raw_bytes.decode("utf-8", errors="replace"))


def fetch_contour_sales_detailed(
    contour_name: str,
    base_url: str,
    login: str,
    pass_sha1: str,
    d_from: dt.date,
    d_to: dt.date,
) -> tuple[list[dict], dict]:
    """Single auth -> OLAP POST -> logout session for one iikoChain contour."""
    base_url = base_url.rstrip("/")
    secrets = (pass_sha1,)
    auth_qs = urllib.parse.urlencode({"login": login, "pass": pass_sha1})
    auth_url = f"{base_url}/resto/api/auth?{auth_qs}"
    key = ""
    try:
        key_bytes = _urlopen_with_retry(lambda: urllib.request.Request(auth_url, method="GET"), timeout=30)
        key = key_bytes.decode("utf-8", errors="replace").strip()
    except urllib.error.HTTPError as exc:
        body = _redact(exc.read().decode("utf-8", errors="replace"), secrets)
        raise RuntimeError(f"{contour_name} auth HTTP {exc.code}: {body}") from None
    except Exception as exc:
        raise RuntimeError(f"{contour_name} auth error: {_redact(str(exc), secrets)}") from None

    if not key:
        raise RuntimeError(f"{contour_name} auth returned empty session key")
    secrets = (pass_sha1, key)

    field_candidates = [
        ["OpenDate.Typed", "Department", "Department.Code", "OrderType", "PayTypes.Combo", "CloseTime.Minutes15", "HourClose", "Storned"],
        ["OpenDate.Typed", "Department", "Department.Code", "OrderType", "CloseTime.Minutes15", "HourClose", "Storned"],
        ["OpenDate.Typed", "Department", "Department.Code", "OrderType", "HourClose", "Storned"],
        ["OpenDate.Typed", "Department", "OrderType", "HourClose", "Storned"],
    ]

    rows_out: list[dict] = []
    used_schema_idx = -1
    t0 = time.monotonic()
    try:
        raw = None
        last_err = None
        for idx, group_fields in enumerate(field_candidates):
            olap_cfg = {
                "reportType": "SALES",
                "buildSummary": False,
                "groupByRowFields": group_fields,
                "groupByColFields": [],
                "aggregateFields": ["DishDiscountSumInt", "DishSumInt", "DiscountSum", "UniqOrderId"],
                "filters": {
                    "OpenDate.Typed": {
                        "filterType": "DateRange",
                        "periodType": "CUSTOM",
                        "from": d_from.isoformat(),
                        "to": d_to.isoformat(),
                        "includeLow": True,
                        "includeHigh": True,
                    },
                    "DeletedWithWriteoff": {"filterType": "IncludeValues", "values": ["NOT_DELETED"]},
                    "OrderDeleted": {"filterType": "IncludeValues", "values": ["NOT_DELETED"]},
                },
            }
            try:
                raw = _post_olap_once(base_url, key, olap_cfg)
                used_schema_idx = idx
                if idx > 0:
                    print(f"{contour_name}: fell back to OLAP schema #{idx + 1}")
                break
            except urllib.error.HTTPError as exc:
                body = _redact(exc.read().decode("utf-8", errors="replace"), secrets)
                last_err = RuntimeError(f"{contour_name} OLAP HTTP {exc.code}: {body}")
                if exc.code == 400 and idx < len(field_candidates) - 1:
                    continue
                raise last_err from None
            except Exception as exc:
                raise RuntimeError(f"{contour_name} OLAP error: {_redact(str(exc), secrets)}") from None

        if raw is None:
            raise last_err or RuntimeError(f"{contour_name} OLAP returned no data")

        has_min15_close = False
        data_rows = raw.get("data", []) if isinstance(raw, dict) else []
        for item in data_rows:
            day_str = str(item.get("OpenDate.Typed", ""))[:10]
            if not day_str:
                continue
            dept = str(item.get("Department", "") or "").strip() or "(без точки)"
            dept_code = str(item.get("Department.Code", "") or "").strip()
            point_key, point_title = resolve_point(contour_name, dept, dept_code)
            order_type = str(item.get("OrderType", "") or "").strip() or "(не указан)"
            pay_combo = str(item.get("PayTypes.Combo", "") or "").strip() if "PayTypes.Combo" in item else ""
            slot_close = normalize_half_hour(item.get("CloseTime.Minutes15"), item.get("HourClose"))
            if slot_close.endswith(":30"):
                has_min15_close = True
            storned = is_storned_value(item.get("Storned")) if "Storned" in item else False

            rev = Decimal(str(item.get("DishDiscountSumInt") or 0))
            gross = Decimal(str(item.get("DishSumInt") or 0))
            disc = Decimal(str(item.get("DiscountSum") or 0))
            chk = int(round(float(item.get("UniqOrderId") or 0)))

            rows_out.append(
                {
                    "contour": contour_name,
                    "day": day_str,
                    "dept": dept,
                    "point_key": point_key,
                    "point_title": point_title,
                    "order_type": order_type,
                    "channel": map_channel(order_type),
                    "pay_combo": pay_combo or "(не указано)",
                    "pay_group": map_pay_group(pay_combo),
                    "s_close": slot_close,
                    "storned": storned,
                    "rev": rev,
                    "gross": gross,
                    "disc": disc,
                    "checks": chk,
                }
            )
    finally:
        try:
            logout_url = f"{base_url}/resto/api/logout?{urllib.parse.urlencode({'key': key})}"
            with urllib.request.urlopen(urllib.request.Request(logout_url, method="GET"), timeout=20):
                pass
        except Exception:
            pass

    elapsed = round(time.monotonic() - t0, 1)
    telemetry = {
        "rows": len(rows_out),
        "elapsed_s": elapsed,
        "schema": f"v{used_schema_idx + 1}" if used_schema_idx >= 0 else "none",
        "has_pay_types": used_schema_idx == 0,
        "has_min15": used_schema_idx in (0, 1),
        "has_30_slot": has_min15_close,
    }
    return rows_out, telemetry


def fetch_in_work_deliveries() -> tuple[list[dict], dict]:
    """Read-only fetch of live unclosed delivery orders from PostgreSQL fuji_new."""
    host = os.environ.get("FUJI_PG_HOST", "").strip()
    port_raw = os.environ.get("FUJI_PG_PORT", "").strip()
    dbname = os.environ.get("FUJI_PG_DB", "").strip()
    user = os.environ.get("FUJI_PG_USER", "").strip()
    password = os.environ.get("FUJI_PG_PASSWORD", "").strip()
    sslmode = os.environ.get("FUJI_PG_SSLMODE", "prefer").strip() or "prefer"

    if not all((host, port_raw, dbname, user, password)):
        return [], {"status": "skipped_no_env"}

    import psycopg

    t0 = time.monotonic()
    conn = psycopg.connect(
        host=host,
        port=int(port_raw),
        dbname=dbname,
        user=user,
        password=password,
        sslmode=sslmode,
        connect_timeout=10,
        options="-c default_transaction_read_only=on -c statement_timeout=15000",
    )
    try:
        with conn.transaction():
            with conn.cursor() as cur:
                cur.execute("SET LOCAL TRANSACTION READ ONLY;")
                cur.execute("SHOW transaction_read_only;")
                ro = cur.fetchone()[0]
                if ro != "on":
                    raise RuntimeError(f"Safety check failed: transaction_read_only={ro}")
                cur.execute(IN_WORK_SQL)
                fetched = cur.fetchall()
    finally:
        conn.close()

    out = []
    for org_id, dep_code, dep_name, status, order_type, cnt, sum_rub in fetched:
        point_key, point_title = resolve_point("fuji", dep_name, dep_code, org_id)
        stage = STAGE_MAP.get(status, "kitchen")
        out.append(
            {
                "point_key": point_key,
                "point_title": point_title,
                "status": status,
                "stage": stage,
                "order_type": order_type,
                "cnt": int(cnt or 0),
                "sum": Decimal(str(sum_rub or 0)),
            }
        )

    elapsed = round(time.monotonic() - t0, 1)
    return out, {"status": "ok", "rows": len(out), "elapsed_s": elapsed}


def _d2f(v: Decimal) -> float:
    return round(float(v), 2)


def _new_point_slot() -> dict:
    return {
        "key": "",
        "title": "",
        "contour": "",
        "rev": Decimal("0"),
        "rev_fuji": Decimal("0"),
        "rev_sakura": Decimal("0"),
        "checks": 0,
        "checks_fuji": 0,
        "checks_sakura": 0,
        "open_rev": Decimal("0"),
        "open_cnt": 0,
        "stages": {"kitchen": [Decimal("0"), 0], "waiting": [Decimal("0"), 0], "onway": [Decimal("0"), 0], "delivered": [Decimal("0"), 0]},
        "sc": defaultdict(Decimal),
        "sc_fuji": defaultdict(Decimal),
        "sc_sakura": defaultdict(Decimal),
        "sc_chk": defaultdict(int),
        "has_fuji": False,
        "has_sakura": False,
    }


def _compact_slot_dict(d: dict) -> dict:
    return {k: _d2f(v) for k, v in d.items() if v != 0}


def aggregate_day_v3(all_rows: list[dict], day_str: str, in_work_rows: list[dict] | None = None) -> dict:
    merged: dict[str, dict] = {}
    split: dict[str, dict] = {}

    summary = {
        c: {
            "rev": Decimal("0"),
            "gross": Decimal("0"),
            "disc": Decimal("0"),
            "checks": 0,
            "open_rev": Decimal("0"),
            "open_cnt": 0,
            "stages": {"kitchen": [Decimal("0"), 0], "waiting": [Decimal("0"), 0], "onway": [Decimal("0"), 0], "delivered": [Decimal("0"), 0]},
            "sc": defaultdict(lambda: [Decimal("0"), 0]),
            "ch": defaultdict(lambda: [Decimal("0"), 0]),
            "pg": defaultdict(lambda: [Decimal("0"), 0]),
        }
        for c in ("total", "fuji", "sakura")
    }

    for r in all_rows:
        if r["day"] != day_str or not r["s_close"]:
            continue
        is_storned = r["storned"]
        c_key = r["contour"]
        p_key = r["point_key"]
        p_title = r["point_title"]
        split_key = f"{c_key}:{p_key}"

        for target_map, tk, t_title, t_contour in (
            (merged, p_key, p_title, "both"),
            (split, split_key, p_title, c_key),
        ):
            slot = target_map.get(tk)
            if slot is None:
                slot = _new_point_slot()
                slot["key"] = tk
                slot["title"] = t_title
                slot["contour"] = t_contour
                target_map[tk] = slot

            slot["rev"] += r["rev"]
            if c_key == "fuji":
                slot["rev_fuji"] += r["rev"]
                slot["has_fuji"] = True
                slot["sc_fuji"][r["s_close"]] += r["rev"]
            else:
                slot["rev_sakura"] += r["rev"]
                slot["has_sakura"] = True
                slot["sc_sakura"][r["s_close"]] += r["rev"]
            slot["sc"][r["s_close"]] += r["rev"]

            if not is_storned:
                slot["checks"] += r["checks"]
                if c_key == "fuji":
                    slot["checks_fuji"] += r["checks"]
                else:
                    slot["checks_sakura"] += r["checks"]
                slot["sc_chk"][r["s_close"]] += r["checks"]

        for sk in ("total", c_key):
            b = summary[sk]
            b["rev"] += r["rev"]
            b["gross"] += r["gross"]
            b["disc"] += r["disc"]
            b["ch"][r["channel"]][0] += r["rev"]
            b["pg"][r["pay_group"]][0] += r["rev"]
            b["sc"][r["s_close"]][0] += r["rev"]
            if not is_storned:
                b["checks"] += r["checks"]
                b["ch"][r["channel"]][1] += r["checks"]
                b["pg"][r["pay_group"]][1] += r["checks"]
                b["sc"][r["s_close"]][1] += r["checks"]

    for iw in in_work_rows or []:
        p_key = iw["point_key"]
        p_title = iw["point_title"]
        split_key = f"fuji:{p_key}"
        st = iw["stage"]

        for target_map, tk, t_title, t_contour in (
            (merged, p_key, p_title, "both"),
            (split, split_key, p_title, "fuji"),
        ):
            slot = target_map.get(tk)
            if slot is None:
                slot = _new_point_slot()
                slot["key"] = tk
                slot["title"] = t_title
                slot["contour"] = t_contour
                target_map[tk] = slot
            slot["open_rev"] += iw["sum"]
            slot["open_cnt"] += iw["cnt"]
            slot["stages"][st][0] += iw["sum"]
            slot["stages"][st][1] += iw["cnt"]
            slot["has_fuji"] = True

        for sk in ("total", "fuji"):
            b = summary[sk]
            b["open_rev"] += iw["sum"]
            b["open_cnt"] += iw["cnt"]
            b["stages"][st][0] += iw["sum"]
            b["stages"][st][1] += iw["cnt"]

    def serialize_points(pmap: dict[str, dict]) -> list[dict]:
        items = []
        for slot in pmap.values():
            if slot["rev"] == 0 and slot["open_rev"] == 0 and slot["checks"] == 0 and slot["open_cnt"] == 0:
                continue
            contour_tag = slot["contour"]
            if contour_tag == "both":
                if slot["has_fuji"] and slot["has_sakura"]:
                    contour_tag = "both"
                elif slot["has_sakura"]:
                    contour_tag = "sakura"
                else:
                    contour_tag = "fuji"
            items.append(
                {
                    "k": slot["key"],
                    "t": slot["title"],
                    "c": contour_tag,
                    "rev": _d2f(slot["rev"]),
                    "rf": _d2f(slot["rev_fuji"]),
                    "rs": _d2f(slot["rev_sakura"]),
                    "chk": int(slot["checks"]),
                    "cf": int(slot["checks_fuji"]),
                    "cs": int(slot["checks_sakura"]),
                    "o_rev": _d2f(slot["open_rev"]),
                    "o_cnt": int(slot["open_cnt"]),
                    "st": {k: [_d2f(v[0]), int(v[1])] for k, v in slot["stages"].items() if v[1] > 0},
                    "sc": _compact_slot_dict(slot["sc"]),
                    "scf": _compact_slot_dict(slot["sc_fuji"]),
                    "scs": _compact_slot_dict(slot["sc_sakura"]),
                }
            )
        items.sort(key=lambda x: (-(x["rev"] + x["o_rev"]), -x["rev"], x["t"]))
        return items

    sum_out = {}
    for sk, b in summary.items():
        ch_rows = [
            [ch_name, _d2f(b["ch"][ch_name][0]), int(b["ch"][ch_name][1])]
            for ch_name in ("Доставка", "Самовывоз", "Зал")
            if ch_name in b["ch"] and (b["ch"][ch_name][0] != 0 or b["ch"][ch_name][1] != 0)
        ]
        pg_rows = sorted(
            [[k, _d2f(v[0]), int(v[1])] for k, v in b["pg"].items() if v[0] != 0 or v[1] != 0],
            key=lambda x: -x[1],
        )
        sum_out[sk] = {
            "rev": _d2f(b["rev"]),
            "disc": _d2f(b["disc"]),
            "checks": int(b["checks"]),
            "open_rev": _d2f(b["open_rev"]),
            "open_cnt": int(b["open_cnt"]),
            "stages": {k: [_d2f(v[0]), int(v[1])] for k, v in b["stages"].items()},
            "sc": {k: [_d2f(v[0]), int(v[1])] for k, v in b["sc"].items() if v[0] != 0 or v[1] != 0},
            "ch": ch_rows,
            "pg": pg_rows,
        }

    return {
        "summary": sum_out,
        "merged": serialize_points(merged),
        "split": serialize_points(split),
    }


def compute_digest(canonical_basis: bytes, password: str) -> str:
    mac = hmac.new(password.encode("utf-8"), digestmod=hashlib.sha256)
    mac.update(TEMPLATE_VERSION.encode("utf-8"))
    mac.update(b"\n")
    mac.update(canonical_basis)
    return mac.hexdigest()


def encrypt_payload(canonical_json: bytes, password: str) -> dict:
    salt = os.urandom(16)
    iv = os.urandom(12)
    kdf = PBKDF2HMAC(
        algorithm=hashes.SHA256(),
        length=32,
        salt=salt,
        iterations=PBKDF2_ITERATIONS,
    )
    key = kdf.derive(password.encode("utf-8"))
    ct = AESGCM(key).encrypt(iv, canonical_json, None)
    return {
        "v": 1,
        "iter": PBKDF2_ITERATIONS,
        "salt": base64.b64encode(salt).decode("ascii"),
        "iv": base64.b64encode(iv).decode("ascii"),
        "ct": base64.b64encode(ct).decode("ascii"),
    }


def verify_encryption_and_no_leak(html: str, password: str, dept_names: list[str]) -> None:
    m = re.search(r"let\s+currentEnc\s*=\s*(\{.*?\});", html)
    if not m:
        raise RuntimeError("Self-check FAIL: currentEnc payload not found in generated HTML")
    enc = json.loads(m.group(1))
    kdf = PBKDF2HMAC(
        algorithm=hashes.SHA256(),
        length=32,
        salt=base64.b64decode(enc["salt"]),
        iterations=int(enc["iter"]),
    )
    key = kdf.derive(password.encode("utf-8"))
    pt = AESGCM(key).decrypt(base64.b64decode(enc["iv"]), base64.b64decode(enc["ct"]), None)
    parsed = json.loads(pt.decode("utf-8"))
    if "days" not in parsed or "meta" not in parsed:
        raise RuntimeError("Self-check FAIL: decrypted payload missing expected keys")

    outside = html[: m.start()] + html[m.end() :]
    for name in dept_names:
        if len(name) >= 6 and name != "(без точки)" and name in outside:
            raise RuntimeError("Self-check FAIL: plaintext department name leaked outside currentEnc")


def read_meta_int(html_path: Path, name: str) -> int | None:
    if not html_path.exists():
        return None
    text = html_path.read_text(encoding="utf-8", errors="ignore")
    m = re.search(rf'<meta\s+name="{re.escape(name)}"\s+content="(\d+)"', text)
    return int(m.group(1)) if m else None


def read_existing_digest(html_path: Path) -> str | None:
    if not html_path.exists():
        return None
    text = html_path.read_text(encoding="utf-8", errors="ignore")
    m = re.search(r'<meta\s+name="data-digest"\s+content="([0-9a-f]{64})"', text)
    return m.group(1) if m else None


def render_encrypted_html(enc_obj: dict, digest: str, updated_epoch: int) -> str:
    enc_json = json.dumps(enc_obj, separators=(",", ":"))
    return f"""<!doctype html>
<html lang="ru">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover">
<meta name="robots" content="noindex, nofollow">
<meta name="data-digest" content="{digest}">
<meta name="updated-epoch" content="{updated_epoch}">
<title>Фуджи — пульс дня</title>
<style>
  :root {{
    --bg: #f1f4f3;
    --surface: #ffffff;
    --ink: #17272e;
    --dark: #133c36;
    --primary: #215951;
    --primary-soft: #e7f1ef;
    --line: #dce5e3;
    --line-strong: #9eb5b0;
    --muted: #5d7076;
    --warn: #8d5411;
    --warn-bg: #fdf5e7;
    --warn-line: #e9cfa0;
    --radius: 10px;
  }}
  * {{ box-sizing: border-box; -webkit-tap-highlight-color: transparent; }}
  html {{
    background: var(--bg);
    color: var(--ink);
    font: 14px/1.35 -apple-system, BlinkMacSystemFont, 'SF Pro Text', 'Segoe UI', Roboto, Arial, sans-serif;
  }}
  body {{ margin: 0; padding: 10px 10px 28px; }}

  /* Password screen */
  #auth-gate {{
    min-height: calc(100vh - 38px);
    display: flex;
    align-items: center;
    justify-content: center;
    padding: 12px;
  }}
  #auth-gate.hidden {{ display: none; }}
  .auth-card {{
    width: 100%;
    max-width: 360px;
    background: var(--surface);
    border-radius: 14px;
    border-top: 4px solid var(--primary);
    box-shadow: 0 8px 28px rgba(19, 60, 54, 0.1);
    padding: 24px 22px 20px;
  }}
  .auth-kicker {{ font-size: 11px; font-weight: 700; letter-spacing: 0.08em; text-transform: uppercase; color: var(--primary); margin-bottom: 4px; }}
  .auth-title {{ font-size: 22px; font-weight: 700; color: var(--dark); margin: 0 0 16px; }}
  .auth-input {{
    width: 100%; height: 44px; padding: 0 13px; border: 1px solid var(--line-strong);
    border-radius: 9px; font-size: 16px; color: var(--ink); background: #fafcfc;
  }}
  .auth-input:focus {{ outline: none; border-color: var(--primary); box-shadow: 0 0 0 3px rgba(33, 89, 81, 0.14); }}
  .auth-row {{ display: flex; align-items: center; gap: 8px; margin: 12px 0 14px; font-size: 13px; color: var(--muted); }}
  .auth-row label {{ display: inline-flex; align-items: center; gap: 7px; cursor: pointer; }}
  .auth-btn {{
    width: 100%; height: 44px; border: 0; border-radius: 9px; background: var(--primary);
    color: #fff; font-size: 15px; font-weight: 700; cursor: pointer;
  }}
  .auth-btn:active {{ background: var(--dark); }}
  .auth-btn:disabled {{ opacity: 0.65; }}
  .auth-err {{
    display: none; margin-top: 10px; padding: 9px 11px; border-radius: 8px;
    background: #fdf0f0; border: 1px solid #ebc7c7; color: #8c2323; font-size: 12.5px;
  }}
  .auth-err.visible {{ display: block; }}

  /* App shell */
  main#app {{ display: none; max-width: 1280px; margin: 0 auto; }}
  main#app.visible {{ display: block; }}

  .hdr {{
    background: var(--surface);
    border-radius: var(--radius);
    border-top: 4px solid var(--primary);
    box-shadow: 0 1px 4px rgba(19, 60, 54, 0.06);
    padding: 11px 13px 10px;
    margin-bottom: 10px;
  }}
  .hdr-top {{
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 8px;
    margin-bottom: 9px;
  }}
  .title-wrap {{ min-width: 0; }}
  h1 {{
    margin: 0;
    font-size: 18px;
    line-height: 1.15;
    font-weight: 800;
    color: var(--dark);
    letter-spacing: -0.01em;
    white-space: nowrap;
    overflow: hidden;
    text-overflow: ellipsis;
  }}
  .upd-line {{
    display: flex;
    align-items: center;
    gap: 6px;
    margin-top: 2px;
    font-size: 12px;
    color: var(--muted);
    font-variant-numeric: tabular-nums;
  }}
  .dot {{
    width: 7px; height: 7px; border-radius: 50%; background: #269a71;
    box-shadow: 0 0 0 3px rgba(38, 154, 113, 0.18); flex-shrink: 0;
  }}
  .dot.idle {{ background: #9db0b4; box-shadow: none; }}
  .hdr-actions {{ display: flex; align-items: center; gap: 6px; flex-shrink: 0; }}
  .icon-btn {{
    height: 34px; padding: 0 10px; border: 1px solid var(--line-strong);
    background: #fff; color: var(--dark); border-radius: 8px;
    font-size: 12.5px; font-weight: 600; text-decoration: none;
    display: inline-flex; align-items: center; justify-content: center;
    cursor: pointer; white-space: nowrap;
  }}
  .icon-btn:active {{ background: var(--primary-soft); }}
  .icon-btn.sq {{ width: 34px; padding: 0; font-size: 16px; }}

  .ctrl-row {{
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 7px;
    flex-wrap: wrap;
  }}
  .seg {{
    display: inline-flex;
    background: var(--primary-soft);
    border-radius: 8px;
    padding: 3px;
    gap: 2px;
  }}
  .seg.full {{ display: flex; width: 100%; }}
  .seg.full .seg-btn {{ flex: 1; text-align: center; }}
  .seg-btn {{
    border: 0;
    background: transparent;
    color: var(--dark);
    font: 600 12.5px/1 -apple-system, BlinkMacSystemFont, 'Segoe UI', Arial, sans-serif;
    padding: 8px 10px;
    border-radius: 6px;
    cursor: pointer;
    white-space: nowrap;
  }}
  .seg-btn.active {{
    background: var(--primary);
    color: #fff;
    box-shadow: 0 1px 2px rgba(19, 60, 54, 0.2);
  }}
  @media (max-width: 560px) {{
    .ctrl-row {{ flex-wrap: nowrap; gap: 5px; }}
    .ctrl-row .seg:first-child {{ flex: 1; min-width: 0; display: flex; }}
    .ctrl-row .seg:first-child .seg-btn {{ flex: 1; padding: 8px 4px; font-size: 11.8px; }}
    .ctrl-row .seg:last-child .seg-btn {{ padding: 8px 8px; font-size: 11.8px; }}
  }}

  /* 3 KPI cards always in 1 row */
  .kpis {{
    display: grid;
    grid-template-columns: repeat(3, minmax(0, 1fr));
    gap: 7px;
    margin-bottom: 8px;
  }}
  .kpi {{
    background: var(--surface);
    border-radius: var(--radius);
    padding: 10px 9px 9px;
    box-shadow: 0 1px 4px rgba(19, 60, 54, 0.06);
    border-left: 3.5px solid var(--primary);
    min-width: 0;
  }}
  .kpi.work {{ border-left-color: #d08c30; background: #fffcf6; }}
  .kpi.total {{ border-left-color: var(--dark); background: #eff5f4; }}
  .kpi-lbl {{
    font-size: 10.5px; font-weight: 700; text-transform: uppercase;
    letter-spacing: 0.03em; color: var(--muted); margin-bottom: 3px;
  }}
  .kpi-val {{
    font-size: 20px; font-weight: 800; color: var(--dark);
    font-variant-numeric: tabular-nums; line-height: 1.1; letter-spacing: -0.02em;
    white-space: nowrap; overflow: hidden; text-overflow: ellipsis;
  }}
  .kpi.work .kpi-val {{ color: var(--warn); }}
  .kpi-sub {{
    font-size: 10.5px; color: var(--muted); margin-top: 3px;
    font-variant-numeric: tabular-nums; line-height: 1.25;
    white-space: nowrap; overflow: hidden; text-overflow: ellipsis;
  }}
  @media (max-width: 480px) {{
    .kpis {{ gap: 5px; }}
    .kpi {{ padding: 8px 7px 7px; }}
    .kpi-val {{ font-size: 17px; }}
    .kpi-lbl {{ font-size: 9.6px; }}
    .kpi-sub {{ font-size: 9.7px; }}
  }}

  .stages-bar {{
    display: none;
    background: var(--warn-bg);
    border: 1px solid var(--warn-line);
    border-radius: 8px;
    color: var(--warn);
    font-size: 11.5px;
    font-weight: 600;
    padding: 6px 10px;
    margin-bottom: 10px;
    font-variant-numeric: tabular-nums;
    text-align: center;
  }}
  .stages-bar.visible {{ display: block; }}

  .notice {{
    display: none;
    background: var(--warn-bg);
    border: 1px solid var(--warn-line);
    border-radius: 8px;
    color: var(--warn);
    font-size: 12px;
    padding: 7px 10px;
    margin-bottom: 9px;
  }}
  .notice.visible {{ display: block; }}

  /* Main card & view switcher */
  .view-bar {{ margin-bottom: 8px; }}
  .card {{
    background: var(--surface);
    border-radius: var(--radius);
    box-shadow: 0 1px 4px rgba(19, 60, 54, 0.06);
    overflow: hidden;
    margin-bottom: 10px;
  }}
  .empty-state {{ padding: 24px 14px; text-align: center; color: var(--muted); font-size: 13px; }}

  /* View 1: Points vertical (100% width, zero horizontal scroll) */
  table.pts {{
    width: 100%; border-collapse: collapse; font-variant-numeric: tabular-nums;
  }}
  table.pts th, table.pts td {{
    padding: 9px 7px; border-bottom: 1px solid var(--line); text-align: right; white-space: nowrap;
  }}
  table.pts thead th {{
    background: #e6efed; color: var(--dark); font-size: 11px; font-weight: 700;
    padding: 8px 7px; border-bottom: 1.5px solid var(--primary);
  }}
  table.pts th.l, table.pts td.l {{ text-align: left; white-space: normal; }}
  table.pts td.name-cell {{ width: 44%; font-size: 13px; line-height: 1.22; color: var(--dark); }}
  table.pts tr.pt-row {{ cursor: pointer; }}
  table.pts tr.pt-row:active td {{ background: #eef6f4; }}
  table.pts tr.tot-row td {{
    background: #ddebe8; font-weight: 800; color: var(--dark);
    font-size: 13px; border-bottom: 1.5px solid var(--primary);
  }}
  table.pts tr.sub-row td {{
    background: #eef4f3; font-weight: 700; color: var(--dark); font-size: 12.5px;
    border-top: 1.5px solid var(--line-strong);
  }}
  table.pts tr.sub-row.sakura td {{ background: #fbf2e3; color: var(--warn); }}
  table.pts td.w-col {{ color: var(--warn); }}
  table.pts td.t-col {{ font-weight: 700; color: var(--dark); position: relative; }}
  .bar-bg {{
    position: absolute; left: 0; bottom: 0; height: 2.5px; background: var(--primary); opacity: 0.45;
  }}
  .cnt-sub {{ display: block; font-size: 10px; font-weight: 400; color: var(--muted); margin-top: 1px; }}
  .pill {{
    display: inline-block; font-size: 9.2px; font-weight: 700; padding: 1px 4px;
    border-radius: 4px; margin-left: 4px; vertical-align: middle;
  }}
  .pill.both {{ background: #cfe5df; color: #133c36; }}
  .pill.fuji {{ background: #e8f1ef; color: #215951; }}
  .pill.sakura {{ background: #f9ebd2; color: #8d5411; }}
  .chev {{ color: #8ca0a4; font-size: 11px; margin-right: 4px; display: inline-block; transition: transform .15s; }}
  tr.expanded .chev {{ transform: rotate(90deg); color: var(--primary); }}
  tr.detail-row {{ display: none; }}
  tr.detail-row.open {{ display: table-row; }}
  tr.detail-row td {{
    background: #f5f9f8; text-align: left; white-space: normal;
    padding: 8px 10px; border-bottom: 1px solid var(--line-strong); font-size: 11.8px; color: var(--dark);
  }}
  .hh-chips {{ display: flex; flex-wrap: wrap; gap: 4px; margin-top: 5px; }}
  .hh-chip {{
    background: #fff; border: 1px solid var(--line); border-radius: 5px;
    padding: 2px 6px; font-size: 11px; font-variant-numeric: tabular-nums;
  }}
  .hh-chip b {{ color: var(--dark); }}

  /* View 2: Half-hours vertical (100% width, zero horizontal scroll) */
  table.hh {{
    width: 100%; border-collapse: collapse; font-variant-numeric: tabular-nums; font-size: 12.5px;
  }}
  table.hh th, table.hh td {{
    padding: 8px 6px; border-bottom: 1px solid var(--line); text-align: right; white-space: nowrap;
  }}
  table.hh thead th {{
    background: #e6efed; color: var(--dark); font-size: 10.8px; font-weight: 700;
    border-bottom: 1.5px solid var(--primary);
  }}
  table.hh th.c, table.hh td.c {{ text-align: center; }}
  table.hh tr.tot-row td {{
    background: #ddebe8; font-weight: 800; color: var(--dark); border-bottom: 1.5px solid var(--primary);
  }}
  table.hh tr.cur-row td {{ background: #eef6f4; font-weight: 600; }}
  table.hh td.slot-cell {{ font-weight: 600; color: var(--dark); font-size: 12px; }}
  table.hh td.val-bold {{ font-weight: 700; color: var(--dark); }}
  table.hh .hide-xs {{ }}
  @media (max-width: 440px) {{
    table.hh .hide-xs {{ display: none; }}
    table.hh {{ font-size: 12px; }}
    table.hh th, table.hh td {{ padding: 8px 5px; }}
  }}

  /* View 3: Matrix (only 1 sticky left column = Point, totals on the right) */
  .mx-wrap {{ overflow-x: auto; -webkit-overflow-scrolling: touch; }}
  table.mx {{
    width: 100%; border-collapse: separate; border-spacing: 0;
    font-variant-numeric: tabular-nums; font-size: 11.2px;
  }}
  table.mx th, table.mx td {{
    padding: 6px 6px; border-right: 1px solid var(--line); border-bottom: 1px solid var(--line);
    text-align: right; white-space: nowrap; background: #fff;
  }}
  table.mx thead th {{
    background: #e6efed; color: var(--dark); font-size: 10.5px; font-weight: 700;
    text-align: center; border-bottom: 1.5px solid var(--primary); padding: 7px 5px;
  }}
  table.mx thead th.cur-col {{ background: #cde4de; }}
  table.mx .st-name {{
    position: sticky; left: 0; z-index: 3;
    min-width: 180px; max-width: 205px; text-align: left;
    overflow: hidden; text-overflow: ellipsis;
    border-right: 1.5px solid var(--line-strong);
  }}
  table.mx thead th.st-name {{ z-index: 5; background: #ddebe8; }}
  table.mx td.empty {{ color: #c1d0cd; text-align: center; }}
  table.mx td.r-closed {{ font-weight: 700; color: var(--dark); background: #f4f9f8; border-left: 1.5px solid var(--line-strong); }}
  table.mx td.r-work {{ color: var(--warn); background: #fffaf2; }}
  table.mx td.r-tot {{ font-weight: 800; color: var(--dark); background: #e6f0ee; }}
  table.mx tr.tot-row td {{
    background: #ddebe8; font-weight: 800; color: var(--dark); border-bottom: 1.5px solid var(--primary);
  }}
  table.mx tr.tot-row td.st-name {{ background: #ddebe8; }}
  table.mx tr.tot-row td.r-work {{ background: #f8ebd3; color: var(--warn); }}
  table.mx tr.sub-row td {{ background: #eef4f3; font-weight: 700; color: var(--dark); border-top: 1.5px solid var(--line-strong); }}
  table.mx tr.sub-row td.st-name {{ background: #eef4f3; }}
  table.mx tr.sub-row.sakura td {{ background: #fbf2e3; color: var(--warn); }}
  table.mx tr.sub-row.sakura td.st-name {{ background: #fbf2e3; }}
  table.mx tr.cum-row td {{ background: #f0f6f5; font-weight: 700; color: var(--primary); border-bottom: 0; }}
  table.mx tr.cum-row td.st-name {{ background: #f0f6f5; }}
  @media (max-width: 600px) {{
    table.mx {{ font-size: 11px; }}
    table.mx th, table.mx td {{ padding: 6px 5px; }}
    table.mx .st-name {{ min-width: 124px; max-width: 132px; font-size: 11.2px; }}
  }}

  /* Collapsible Channels & Payments */
  details.extra {{
    background: var(--surface);
    border-radius: var(--radius);
    box-shadow: 0 1px 4px rgba(19, 60, 54, 0.06);
    margin-bottom: 12px;
    overflow: hidden;
  }}
  details.extra summary {{
    list-style: none;
    cursor: pointer;
    padding: 11px 13px;
    font-size: 12.5px;
    font-weight: 700;
    color: var(--dark);
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 8px;
  }}
  details.extra summary::-webkit-details-marker {{ display: none; }}
  details.extra summary::after {{ content: '▾'; color: var(--muted); font-size: 13px; transition: transform .15s; }}
  details.extra[open] summary::after {{ transform: rotate(180deg); }}
  details.extra summary .sum-brief {{ font-weight: 500; color: var(--muted); font-size: 11.8px; font-variant-numeric: tabular-nums; }}
  .extra-grid {{
    display: grid;
    grid-template-columns: repeat(2, minmax(0, 1fr));
    gap: 10px;
    padding: 0 12px 12px;
    border-top: 1px solid var(--line);
    padding-top: 10px;
  }}
  @media (max-width: 720px) {{ .extra-grid {{ grid-template-columns: 1fr; }} }}
  .mini-tbl {{ width: 100%; border-collapse: collapse; font-size: 12px; font-variant-numeric: tabular-nums; }}
  .mini-tbl th, .mini-tbl td {{ padding: 6px 5px; border-bottom: 1px solid var(--line); text-align: right; }}
  .mini-tbl th.l, .mini-tbl td.l {{ text-align: left; }}
  .mini-tbl thead th {{ font-size: 10.5px; color: var(--muted); font-weight: 700; border-bottom: 1.5px solid var(--line-strong); }}
  .mini-tbl tr:last-child td {{ border-bottom: 0; }}

  /* Minimal footer */
  .foot {{
    display: flex;
    align-items: center;
    justify-content: space-between;
    padding: 4px 4px 0;
    font-size: 11.5px;
    color: var(--muted);
  }}
  .link-btn {{
    border: 0; background: transparent; color: var(--muted);
    font-size: 12px; font-weight: 600; cursor: pointer; padding: 6px 8px;
    text-decoration: underline;
  }}
</style>
</head>
<body>

<section id="auth-gate" aria-label="Вход">
  <form class="auth-card" id="auth-form" autocomplete="off">
    <div class="auth-kicker">Фуджи</div>
    <h2 class="auth-title">Пульс дня</h2>
    <input class="auth-input" id="pw-input" type="password" placeholder="Пароль" autocomplete="current-password" required>
    <div class="auth-row">
      <label><input type="checkbox" id="pw-remember" checked> Запомнить на устройстве</label>
    </div>
    <button class="auth-btn" id="auth-submit" type="submit">Войти</button>
    <div class="auth-err" id="auth-err" role="alert"></div>
  </form>
</section>

<main id="app">
  <header class="hdr">
    <div class="hdr-top">
      <div class="title-wrap">
        <h1 id="main-title">Пульс дня</h1>
        <div class="upd-line">
          <span class="dot" id="live-dot"></span>
          <span id="upd-text">Обновлено</span>
        </div>
      </div>
      <div class="hdr-actions">
        <button type="button" class="icon-btn sq" id="refresh-btn" title="Обновить">↻</button>
        <a class="icon-btn" href="revenue-matrix-2026.html">Матрица →</a>
      </div>
    </div>
    <div class="ctrl-row">
      <div class="seg" role="group" aria-label="Контур">
        <button type="button" class="seg-btn active" data-mode="merged">Вместе</button>
        <button type="button" class="seg-btn" data-mode="split">Разбить</button>
        <button type="button" class="seg-btn" data-mode="fuji">Фуджи</button>
        <button type="button" class="seg-btn" data-mode="sakura">Сакура</button>
      </div>
      <div class="seg" role="group" aria-label="День">
        <button type="button" class="seg-btn active" data-day="today" id="btn-today">Сегодня</button>
        <button type="button" class="seg-btn" data-day="yesterday" id="btn-yesterday">Вчера</button>
      </div>
    </div>
  </header>

  <div class="notice" id="notice-bar"></div>
  <section class="kpis" id="kpi-strip"></section>
  <div class="stages-bar" id="stages-bar"></div>

  <div class="view-bar">
    <div class="seg full" role="group" aria-label="Вид">
      <button type="button" class="seg-btn" data-view="points">По точкам</button>
      <button type="button" class="seg-btn" data-view="hours">По получасам</button>
      <button type="button" class="seg-btn" data-view="matrix">Матрица 30м</button>
    </div>
  </div>

  <section class="card" id="main-card"></section>

  <details class="extra" id="extra-details">
    <summary id="extra-summary">Каналы и оплаты</summary>
    <div class="extra-grid" id="extra-root"></div>
  </details>

  <div class="foot">
    <span>Все суммы в тыс. ₽</span>
    <button type="button" class="link-btn" id="logout-btn">Выйти</button>
  </div>
</main>

<script>
(function() {{
  let currentEnc = {enc_json};
  let currentDigest = {json.dumps(digest)};
  let sessionPassword = null;
  const STORAGE_KEY = 'fuji_matrix_auth_v1';

  const authGate = document.getElementById('auth-gate');
  const authForm = document.getElementById('auth-form');
  const pwInput = document.getElementById('pw-input');
  const pwRemember = document.getElementById('pw-remember');
  const authSubmit = document.getElementById('auth-submit');
  const authErr = document.getElementById('auth-err');
  const appEl = document.getElementById('app');

  function showErr(msg) {{ authErr.textContent = msg; authErr.classList.add('visible'); }}
  function clearErr() {{ authErr.textContent = ''; authErr.classList.remove('visible'); }}
  function b64ToBytes(b64) {{
    const bin = atob(b64);
    const out = new Uint8Array(bin.length);
    for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
    return out;
  }}
  async function decryptObj(encObj, password) {{
    if (!window.crypto || !window.crypto.subtle) throw new Error('NO_WEBCRYPTO');
    const enc = new TextEncoder();
    const baseKey = await window.crypto.subtle.importKey('raw', enc.encode(password), 'PBKDF2', false, ['deriveKey']);
    const aesKey = await window.crypto.subtle.deriveKey(
      {{ name: 'PBKDF2', salt: b64ToBytes(encObj.salt), iterations: encObj.iter, hash: 'SHA-256' }},
      baseKey,
      {{ name: 'AES-GCM', length: 256 }},
      false,
      ['decrypt']
    );
    const plainBuf = await window.crypto.subtle.decrypt(
      {{ name: 'AES-GCM', iv: b64ToBytes(encObj.iv) }},
      aesKey,
      b64ToBytes(encObj.ct)
    );
    return JSON.parse(new TextDecoder('utf-8').decode(plainBuf));
  }}

  function esc(s) {{
    return String(s).replace(/&/g, '&amp;').replace(/"/g, '&quot;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
  }}
  function fmtK(v) {{
    return Math.round(v / 1000).toLocaleString('ru-RU').replace(/\\u00a0/g, ' ');
  }}
  function fmtRub(v) {{
    return Math.round(v).toLocaleString('ru-RU').replace(/\\u00a0/g, ' ') + ' ₽';
  }}
  function fmtInt(v) {{
    return Math.round(v).toLocaleString('ru-RU').replace(/\\u00a0/g, ' ');
  }}
  function fmtDayShort(iso) {{
    const p = iso.split('-');
    const d = new Date(iso + 'T12:00:00Z');
    const wd = ['Вс', 'Пн', 'Вт', 'Ср', 'Чт', 'Пт', 'Сб'][d.getUTCDay()];
    return p[2] + '.' + p[1] + ' (' + wd + ')';
  }}
  function slotRange(s) {{
    const h = s.slice(0, 2);
    return s.endsWith(':30') ? (h + ':30–' + h + ':59') : (h + ':00–' + h + ':29');
  }}
  function heatStyle(v, maxV) {{
    if (!v || v <= 0 || !maxV || maxV <= 0) return '';
    const t = Math.min(1, v / maxV);
    const r = Math.round(255 + (146 - 255) * t);
    const g = Math.round(255 + (206 - 255) * t);
    const b = Math.round(255 + (190 - 255) * t);
    return 'background:rgb(' + r + ',' + g + ',' + b + ')';
  }}

  const OP_SLOTS = [];
  for (let h = 9; h < 24; h++) {{
    OP_SLOTS.push(String(h).padStart(2, '0') + ':00');
    OP_SLOTS.push(String(h).padStart(2, '0') + ':30');
  }}
  for (let h = 0; h < 9; h++) {{
    OP_SLOTS.push(String(h).padStart(2, '0') + ':00');
    OP_SLOTS.push(String(h).padStart(2, '0') + ':30');
  }}

  const state = {{
    dayKey: 'today',
    mode: 'merged',   // merged | split | fuji | sakura
    view: window.innerWidth < 820 ? 'points' : 'matrix',
  }};
  const expandedKeys = new Set();
  let activePayload = null;
  let lastViewRendered = '';

  function syncViewButtons() {{
    document.querySelectorAll('.seg-btn[data-view]').forEach(b => {{
      b.classList.toggle('active', b.dataset.view === state.view);
    }});
  }}

  function renderAll(scrollMatrix) {{
    if (!activePayload) return;
    syncViewButtons();
    const META = activePayload.meta;
    const dayObj = activePayload.days[state.dayKey];
    const dayIso = state.dayKey === 'today' ? META.today : META.yesterday;
    const isToday = state.dayKey === 'today';
    const contourKey = (state.mode === 'fuji' || state.mode === 'sakura') ? state.mode : 'total';
    const sum = dayObj.summary[contourKey];
    const sumF = dayObj.summary.fuji;
    const sumS = dayObj.summary.sakura;

    document.getElementById('main-title').textContent = 'Пульс дня · ' + fmtDayShort(dayIso);
    const updTime = META.updated_samara.slice(11, 16);
    const updDate = META.updated_samara.slice(0, 5);
    const curDate = dayIso.slice(8, 10) + '.' + dayIso.slice(5, 7);
    document.getElementById('upd-text').textContent =
      (isToday || updDate === curDate)
        ? ('Обновлено в ' + updTime)
        : ('Архив дня · снимок ' + updDate + ' ' + updTime);
    document.getElementById('live-dot').classList.toggle('idle', !(isToday && (sum.rev > 0 || sum.open_rev > 0)));

    const noticeBar = document.getElementById('notice-bar');
    const notices = [];
    if (isToday && sum.rev === 0 && sum.open_rev === 0) {{
      notices.push('За сегодня заказов пока нет — откройте «Вчера».');
    }} else if (META.warnings && META.warnings.length && isToday && sum.open_cnt === 0) {{
      notices.push(META.warnings.join(' · '));
    }}
    noticeBar.textContent = notices.join(' ');
    noticeBar.classList.toggle('visible', notices.length > 0);

    // 3 compact KPIs
    const avgChk = sum.checks > 0 ? Math.round(sum.rev / sum.checks) : 0;
    const closedSub = (contourKey === 'total' && sumS.rev > 0)
      ? ('Ф ' + fmtK(sumF.rev) + ' + С ' + fmtK(sumS.rev))
      : (fmtInt(sum.checks) + ' чек · ср ' + fmtInt(avgChk) + ' ₽');
    document.getElementById('kpi-strip').innerHTML =
      '<div class="kpi">' +
        '<div class="kpi-lbl">В кассе</div>' +
        '<div class="kpi-val">' + fmtK(sum.rev) + '</div>' +
        '<div class="kpi-sub">' + esc(closedSub) + '</div>' +
      '</div>' +
      '<div class="kpi work">' +
        '<div class="kpi-lbl">В работе</div>' +
        '<div class="kpi-val">' + (sum.open_rev > 0 ? fmtK(sum.open_rev) : '0') + '</div>' +
        '<div class="kpi-sub">' + (sum.open_cnt > 0 ? (fmtInt(sum.open_cnt) + ' зак.') : (isToday ? 'нет открытых' : 'закрытый день')) + '</div>' +
      '</div>' +
      '<div class="kpi total">' +
        '<div class="kpi-lbl">Итого</div>' +
        '<div class="kpi-val">' + fmtK(sum.rev + sum.open_rev) + '</div>' +
        '<div class="kpi-sub">' + fmtInt(sum.checks + sum.open_cnt) + ' зак.</div>' +
      '</div>';

    // Stages strip if live in-work orders exist
    const stgBar = document.getElementById('stages-bar');
    if (isToday && sum.open_cnt > 0) {{
      const stg = sum.stages || {{}};
      const parts = [];
      if (stg.kitchen && stg.kitchen[1]) parts.push('На кухне ' + stg.kitchen[1]);
      if (stg.waiting && stg.waiting[1]) parts.push('Ждёт курьера ' + stg.waiting[1]);
      if (stg.onway && stg.onway[1]) parts.push('В пути ' + stg.onway[1]);
      if (stg.delivered && stg.delivered[1]) parts.push('У клиента ' + stg.delivered[1]);
      stgBar.textContent = parts.join(' · ');
      stgBar.classList.toggle('visible', parts.length > 0);
    }} else {{
      stgBar.classList.remove('visible');
    }}

    // Prepare point list for current mode
    const rawPts = state.mode === 'split' ? dayObj.split : dayObj.merged;
    const pts = rawPts.filter(p => {{
      if (state.mode === 'fuji') return p.rf > 0 || p.o_rev > 0;
      if (state.mode === 'sakura') return p.rs > 0;
      return true;
    }}).map(p => {{
      const isF = state.mode === 'fuji';
      const isS = state.mode === 'sakura';
      const closed = isF ? p.rf : (isS ? p.rs : p.rev);
      const chk = isF ? p.cf : (isS ? p.cs : p.chk);
      const work = isS ? 0 : p.o_rev;
      const workCnt = isS ? 0 : p.o_cnt;
      const slots = isF ? (p.scf || {{}}) : (isS ? (p.scs || {{}}) : (p.sc || {{}}));
      return {{
        k: p.k, t: p.t, c: p.c,
        closed, chk, rf: p.rf, rs: p.rs,
        work, workCnt, tot: closed + work,
        slots, scf: p.scf || {{}}, scs: p.scs || {{}}, st: p.st || {{}},
      }};
    }}).sort((a, b) => b.tot - a.tot || b.closed - a.closed || a.t.localeCompare(b.t));

    // Active 30-min slots
    const activeSet = new Set();
    for (const p of pts) {{
      for (const [sl, v] of Object.entries(p.slots)) {{
        if (v > 0) activeSet.add(sl);
      }}
    }}
    let firstBi = -1, lastBi = -1;
    for (let i = 0; i < OP_SLOTS.length; i++) {{
      if (activeSet.has(OP_SLOTS[i])) {{
        if (firstBi === -1) firstBi = i;
        lastBi = i;
      }}
    }}
    const slots = firstBi === -1 ? [] : OP_SLOTS.slice(firstBi, lastBi + 1);

    // Split subtotals
    let fClosed = 0, fWork = 0, fWorkCnt = 0, fChk = 0;
    let sClosed = 0, sChk = 0;
    const fSlot = {{}}, sSlot = {{}};
    for (const p of pts) {{
      if (p.c === 'sakura') {{
        sClosed += p.closed; sChk += p.chk;
        for (const [sl, v] of Object.entries(p.slots)) sSlot[sl] = (sSlot[sl] || 0) + v;
      }} else if (p.c === 'fuji') {{
        fClosed += p.closed; fWork += p.work; fWorkCnt += p.workCnt; fChk += p.chk;
        for (const [sl, v] of Object.entries(p.slots)) fSlot[sl] = (fSlot[sl] || 0) + v;
      }}
    }}

    const card = document.getElementById('main-card');
    if (!pts.length) {{
      card.innerHTML = '<div class="empty-state">За этот день данных пока нет</div>';
    }} else if (state.view === 'points') {{
      const maxTot = Math.max(...pts.map(x => x.tot), 1);
      let rowsHtml = '<tr class="tot-row">' +
        '<td class="l">Итого (' + pts.length + ')</td>' +
        '<td>' + fmtK(sum.rev) + '</td>' +
        '<td class="w-col">' + (sum.open_rev > 0 ? fmtK(sum.open_rev) : '—') + '</td>' +
        '<td>' + fmtK(sum.rev + sum.open_rev) + '</td>' +
      '</tr>';

      for (const p of pts) {{
        const open = expandedKeys.has(p.k);
        const pillCls = p.c === 'both' ? 'both' : (p.c === 'sakura' ? 'sakura' : 'fuji');
        const pillTxt = p.c === 'both' ? 'Ф+С' : (p.c === 'sakura' ? 'С' : 'Ф');
        const showPill = state.mode === 'split' || (state.mode === 'merged' && p.c === 'both');
        const barW = Math.max(4, Math.round(p.tot / maxTot * 100));

        const slotChips = OP_SLOTS.filter(sl => (p.slots[sl] || 0) > 0)
          .map(sl => '<span class="hh-chip">' + sl + ' <b>' + fmtK(p.slots[sl]) + '</b></span>').join('');
        const subMeta = ['Чеков: <b>' + fmtInt(p.chk) + '</b>'];
        if (state.mode === 'merged' && p.c === 'both') {{
          subMeta.push('Фуджи: <b>' + fmtK(p.rf) + '</b>');
          subMeta.push('Сакура: <b>' + fmtK(p.rs) + '</b>');
        }}
        if (p.workCnt > 0) {{
          const stNames = {{ kitchen: 'кухня', waiting: 'полка', onway: 'путь', delivered: 'у кл.' }};
          const stTxt = Object.entries(stNames).filter(([k]) => p.st[k]).map(([k, lbl]) => lbl + ' ' + p.st[k][1]).join(', ');
          subMeta.push('В работе: <b>' + p.workCnt + '</b>' + (stTxt ? (' (' + stTxt + ')') : ''));
        }}

        rowsHtml += '<tr class="pt-row' + (open ? ' expanded' : '') + '" data-pk="' + esc(p.k) + '">' +
          '<td class="l name-cell"><span class="chev">›</span><b>' + esc(p.t) + '</b>' +
            (showPill ? ('<span class="pill ' + pillCls + '">' + pillTxt + '</span>') : '') +
          '</td>' +
          '<td>' + (p.closed > 0 ? fmtK(p.closed) : '—') + '</td>' +
          '<td class="w-col">' + (p.work > 0 ? (fmtK(p.work) + '<span class="cnt-sub">' + p.workCnt + ' зак.</span>') : '—') + '</td>' +
          '<td class="t-col">' + fmtK(p.tot) + '<span class="bar-bg" style="width:' + barW + '%"></span></td>' +
        '</tr>' +
        '<tr class="detail-row' + (open ? ' open' : '') + '" data-dpk="' + esc(p.k) + '"><td colspan="4">' +
          '<div>' + subMeta.join(' · ') + '</div>' +
          (slotChips ? ('<div class="hh-chips">' + slotChips + '</div>') : '') +
        '</td></tr>';
      }}

      if (state.mode === 'split') {{
        rowsHtml += '<tr class="sub-row">' +
          '<td class="l">Итого Фуджи</td><td>' + fmtK(fClosed) + '</td>' +
          '<td class="w-col">' + (fWork > 0 ? fmtK(fWork) : '—') + '</td><td>' + fmtK(fClosed + fWork) + '</td>' +
        '</tr>' +
        '<tr class="sub-row sakura">' +
          '<td class="l">Итого Сакура</td><td>' + fmtK(sClosed) + '</td>' +
          '<td class="w-col">—</td><td>' + fmtK(sClosed) + '</td>' +
        '</tr>';
      }}

      card.innerHTML = '<table class="pts"><thead><tr>' +
        '<th class="l">Точка</th><th>В кассе</th><th>В работе</th><th>Итого</th>' +
      '</tr></thead><tbody>' + rowsHtml + '</tbody></table>';

      card.querySelectorAll('tr.pt-row').forEach(tr => {{
        tr.addEventListener('click', () => {{
          const pk = tr.dataset.pk;
          const isOpen = expandedKeys.has(pk);
          if (isOpen) expandedKeys.delete(pk); else expandedKeys.add(pk);
          tr.classList.toggle('expanded', !isOpen);
          const dr = card.querySelector('tr.detail-row[data-dpk="' + CSS.escape(pk) + '"]');
          if (dr) dr.classList.toggle('open', !isOpen);
        }});
      }});
    }} else if (state.view === 'hours') {{
      if (!slots.length) {{
        card.innerHTML = '<div class="empty-state">Нет данных по получасам</div>';
      }} else {{
        const showFS = (state.mode === 'merged' || state.mode === 'split');
        let cum = 0, totF = 0, totS = 0, totV = 0, totC = 0;
        const rowsArr = slots.map(sl => {{
          const fv = (sumF.sc[sl] && sumF.sc[sl][0]) || 0;
          const sv = (sumS.sc[sl] && sumS.sc[sl][0]) || 0;
          const tv = (sum.sc[sl] && sum.sc[sl][0]) || 0;
          const tc = (sum.sc[sl] && sum.sc[sl][1]) || 0;
          cum += tv; totF += fv; totS += sv; totV += tv; totC += tc;
          const isCur = isToday && sl === META.now_slot;
          return '<tr class="' + (isCur ? 'cur-row' : '') + '">' +
            '<td class="c slot-cell">' + slotRange(sl) + '</td>' +
            (showFS ? ('<td class="hide-xs">' + (fv > 0 ? fmtK(fv) : '—') + '</td><td class="hide-xs">' + (sv > 0 ? fmtK(sv) : '—') + '</td>') : '') +
            '<td class="val-bold">' + (tv > 0 ? fmtK(tv) : '—') + '</td>' +
            '<td>' + fmtK(cum) + '</td>' +
            '<td>' + (tc > 0 ? fmtInt(tc) : '—') + '</td>' +
          '</tr>';
        }});
        const headHtml = '<tr><th class="c">Получас</th>' +
          (showFS ? '<th class="hide-xs">Фуджи</th><th class="hide-xs">Сакура</th>' : '') +
          '<th>За 30 мин</th><th>Накопит.</th><th>Чеки</th></tr>';
        const totHtml = '<tr class="tot-row"><td class="c">Итого</td>' +
          (showFS ? ('<td class="hide-xs">' + fmtK(totF) + '</td><td class="hide-xs">' + fmtK(totS) + '</td>') : '') +
          '<td>' + fmtK(totV) + '</td><td>' + fmtK(cum) + '</td><td>' + fmtInt(totC) + '</td></tr>';
        card.innerHTML = '<table class="hh"><thead>' + headHtml + '</thead><tbody>' + totHtml + rowsArr.join('') + '</tbody></table>';
      }}
    }} else {{
      // Matrix 30m: ONLY Point sticky left, totals pinned cleanly on the right
      const totSlot = {{}};
      let maxCell = 0;
      for (const p of pts) {{
        for (const sl of slots) {{
          const v = p.slots[sl] || 0;
          if (v > maxCell) maxCell = v;
          totSlot[sl] = (totSlot[sl] || 0) + v;
        }}
      }}
      let head = '<tr><th class="st-name">Точка</th>';
      for (const sl of slots) {{
        const isCur = isToday && sl === META.now_slot;
        head += '<th class="' + (isCur ? 'cur-col' : '') + '" title="' + slotRange(sl) + '">' + sl + '</th>';
      }}
      head += '<th>В кассе</th><th>В работе</th><th>Итого</th></tr>';

      let body = '<tr class="tot-row"><td class="st-name">Итого (' + pts.length + ')</td>';
      for (const sl of slots) {{
        const v = totSlot[sl] || 0;
        body += '<td>' + (v > 0 ? fmtK(v) : '·') + '</td>';
      }}
      body += '<td class="r-closed">' + fmtK(sum.rev) + '</td>' +
        '<td class="r-work">' + (sum.open_rev > 0 ? fmtK(sum.open_rev) : '—') + '</td>' +
        '<td class="r-tot">' + fmtK(sum.rev + sum.open_rev) + '</td></tr>';

      for (const p of pts) {{
        const pillCls = p.c === 'both' ? 'both' : (p.c === 'sakura' ? 'sakura' : 'fuji');
        const pillTxt = p.c === 'both' ? 'Ф+С' : (p.c === 'sakura' ? 'С' : 'Ф');
        const showPill = state.mode === 'split' || (state.mode === 'merged' && p.c === 'both');
        const nameTip = p.t + (state.mode === 'merged' && p.c === 'both' ? (' (Ф ' + fmtRub(p.rf) + ' + С ' + fmtRub(p.rs) + ')') : '');
        body += '<tr><td class="st-name" title="' + esc(nameTip) + '"><b>' + esc(p.t) + '</b>' +
          (showPill ? ('<span class="pill ' + pillCls + '">' + pillTxt + '</span>') : '') + '</td>';
        for (const sl of slots) {{
          const v = p.slots[sl] || 0;
          if (v > 0) {{
            const cTip = p.t + ' · ' + slotRange(sl) + ': ' + fmtRub(v);
            body += '<td style="' + heatStyle(v, maxCell) + '" title="' + esc(cTip) + '">' + fmtK(v) + '</td>';
          }} else {{
            body += '<td class="empty">·</td>';
          }}
        }}
        body += '<td class="r-closed">' + (p.closed > 0 ? fmtK(p.closed) : '—') + '</td>' +
          '<td class="r-work">' + (p.work > 0 ? fmtK(p.work) : '—') + '</td>' +
          '<td class="r-tot">' + fmtK(p.tot) + '</td></tr>';
      }}

      if (state.mode === 'split') {{
        body += '<tr class="sub-row"><td class="st-name">Итого Фуджи</td>' +
          slots.map(sl => '<td>' + (fSlot[sl] ? fmtK(fSlot[sl]) : '·') + '</td>').join('') +
          '<td class="r-closed">' + fmtK(fClosed) + '</td>' +
          '<td class="r-work">' + (fWork > 0 ? fmtK(fWork) : '—') + '</td>' +
          '<td class="r-tot">' + fmtK(fClosed + fWork) + '</td></tr>' +
        '<tr class="sub-row sakura"><td class="st-name">Итого Сакура</td>' +
          slots.map(sl => '<td>' + (sSlot[sl] ? fmtK(sSlot[sl]) : '·') + '</td>').join('') +
          '<td class="r-closed">' + fmtK(sClosed) + '</td>' +
          '<td class="r-work">—</td>' +
          '<td class="r-tot">' + fmtK(sClosed) + '</td></tr>';
      }}

      let cumM = 0;
      body += '<tr class="cum-row"><td class="st-name">Накопительно</td>' +
        slots.map(sl => {{ cumM += totSlot[sl] || 0; return '<td>' + fmtK(cumM) + '</td>'; }}).join('') +
        '<td class="r-closed">' + fmtK(sum.rev) + '</td>' +
        '<td class="r-work">' + (sum.open_rev > 0 ? fmtK(sum.open_rev) : '—') + '</td>' +
        '<td class="r-tot">' + fmtK(sum.rev + sum.open_rev) + '</td></tr>';

      card.innerHTML = '<div class="mx-wrap" id="mx-wrap"><table class="mx"><thead>' + head + '</thead><tbody>' + body + '</tbody></table></div>';
      if (scrollMatrix || lastViewRendered !== 'matrix') {{
        const wrap = document.getElementById('mx-wrap');
        if (wrap) wrap.scrollLeft = wrap.scrollWidth;
      }}
    }}
    lastViewRendered = state.view;

    // Collapsible Channels & Payments
    const chMap = {{}};
    for (const r of sum.ch) chMap[r[0]] = r[1];
    const dPct = sum.rev > 0 ? Math.round(((chMap['Доставка'] || 0) / sum.rev) * 100) : 0;
    const pPct = sum.rev > 0 ? Math.round(((chMap['Самовывоз'] || 0) / sum.rev) * 100) : 0;
    const zPct = sum.rev > 0 ? Math.max(0, 100 - dPct - pPct) : 0;
    let nc = 0, mix = 0;
    for (const r of sum.pg) {{
      if (r[0] === 'Безналичные') nc += r[1];
      else if (r[0] === 'Смешанная') mix += r[1];
    }}
    const ncPct = sum.rev > 0 ? Math.round(((nc + mix * 0.5) / sum.rev) * 100) : 0;
    document.getElementById('extra-summary').innerHTML =
      '<span>Каналы и оплаты</span>' +
      '<span class="sum-brief">Д ' + dPct + '% · С ' + pPct + '% · З ' + zPct + '%' + (sum.pg.length ? (' · Безнал ' + ncPct + '%') : '') + '</span>';

    const chRows = sum.ch.map(c => {{
      const sh = sum.rev > 0 ? (c[1] / sum.rev * 100).toFixed(0) : '0';
      const avg = c[2] > 0 ? fmtInt(c[1] / c[2]) + ' ₽' : '—';
      return '<tr><td class="l"><b>' + esc(c[0]) + '</b></td><td>' + fmtK(c[1]) + '</td><td>' + sh + '%</td><td>' + fmtInt(c[2]) + '</td><td>' + avg + '</td></tr>';
    }}).join('');
    const pgRows = sum.pg.map(p => {{
      const sh = sum.rev > 0 ? (p[1] / sum.rev * 100).toFixed(0) : '0';
      return '<tr><td class="l"><b>' + esc(p[0]) + '</b></td><td>' + fmtK(p[1]) + '</td><td>' + sh + '%</td><td>' + fmtInt(p[2]) + '</td></tr>';
    }}).join('');
    document.getElementById('extra-root').innerHTML =
      '<div><table class="mini-tbl"><thead><tr><th class="l">Канал</th><th>Сумма</th><th>%</th><th>Чеки</th><th>Ср. чек</th></tr></thead><tbody>' + (chRows || '<tr><td class="l" colspan="5">—</td></tr>') + '</tbody></table></div>' +
      '<div><table class="mini-tbl"><thead><tr><th class="l">Оплата</th><th>Сумма</th><th>%</th><th>Чеки</th></tr></thead><tbody>' + (pgRows || '<tr><td class="l" colspan="4">—</td></tr>') + '</tbody></table></div>';
  }}

  async function checkForUpdate(manual) {{
    if (!sessionPassword) return;
    const btn = document.getElementById('refresh-btn');
    if (manual) btn.textContent = '…';
    try {{
      const res = await fetch(location.pathname + '?t=' + Date.now(), {{ cache: 'no-store' }});
      if (!res.ok) return;
      const text = await res.text();
      const dm = text.match(/<meta\\s+name="data-digest"\\s+content="([0-9a-f]{{64}})"/);
      if (!dm || dm[1] === currentDigest) return;
      const em = text.match(/let\\s+currentEnc\\s*=\\s*(\\{{"v":1,.*?\\}});/);
      if (!em) return;
      const newEnc = JSON.parse(em[1]);
      const newPayload = await decryptObj(newEnc, sessionPassword);
      currentEnc = newEnc;
      currentDigest = dm[1];
      activePayload = newPayload;
      renderAll(false);
    }} catch (e) {{
      // silent background check
    }} finally {{
      if (manual) btn.textContent = '↻';
    }}
  }}

  document.querySelectorAll('.seg-btn[data-mode]').forEach(btn => {{
    btn.addEventListener('click', () => {{
      state.mode = btn.dataset.mode;
      btn.parentElement.querySelectorAll('.seg-btn').forEach(b => b.classList.remove('active'));
      btn.classList.add('active');
      renderAll(false);
    }});
  }});
  document.querySelectorAll('.seg-btn[data-day]').forEach(btn => {{
    btn.addEventListener('click', () => {{
      state.dayKey = btn.dataset.day;
      btn.parentElement.querySelectorAll('.seg-btn').forEach(b => b.classList.remove('active'));
      btn.classList.add('active');
      renderAll(true);
    }});
  }});
  document.querySelectorAll('.seg-btn[data-view]').forEach(btn => {{
    btn.addEventListener('click', () => {{
      state.view = btn.dataset.view;
      renderAll(state.view === 'matrix');
    }});
  }});

  document.getElementById('refresh-btn').addEventListener('click', () => checkForUpdate(true));
  document.getElementById('logout-btn').addEventListener('click', () => {{
    try {{ localStorage.removeItem(STORAGE_KEY); }} catch (e) {{}}
    location.reload();
  }});

  async function tryUnlock(password, save, isAuto) {{
    clearErr();
    authSubmit.disabled = true;
    authSubmit.textContent = 'Открываем…';
    try {{
      const payload = await decryptObj(currentEnc, password);
      sessionPassword = password;
      activePayload = payload;
      if (save) {{ try {{ localStorage.setItem(STORAGE_KEY, password); }} catch (e) {{}} }}
      else {{ try {{ localStorage.removeItem(STORAGE_KEY); }} catch (e) {{}} }}
      authGate.classList.add('hidden');
      appEl.classList.add('visible');
      renderAll(true);
      setInterval(() => checkForUpdate(false), 120000);
    }} catch (err) {{
      if (isAuto) {{ try {{ localStorage.removeItem(STORAGE_KEY); }} catch (e) {{}} }}
      showErr(err && err.message === 'NO_WEBCRYPTO' ? 'Откройте страницу по HTTPS.' : 'Неверный пароль.');
    }} finally {{
      authSubmit.disabled = false;
      authSubmit.textContent = 'Войти';
    }}
  }}

  authForm.addEventListener('submit', e => {{
    e.preventDefault();
    if (!pwInput.value) return;
    tryUnlock(pwInput.value, pwRemember.checked, false);
  }});

  let savedPw = null;
  try {{ savedPw = localStorage.getItem(STORAGE_KEY); }} catch (e) {{}}
  if (savedPw) tryUnlock(savedPw, true, true);
  else pwInput.focus();
}})();
</script>
</body>
</html>
"""


def main() -> int:
    parser = argparse.ArgumentParser(description="Build encrypted Fuji intraday revenue pulse HTML (v3).")
    parser.add_argument("--out", type=Path, help="Output HTML path (defaults to OUT_HTML env or revenue-today.html).")
    parser.add_argument("--force", action="store_true", help="Bypass 4-minute throttle and unchanged digest guard.")
    args = parser.parse_args()

    out_path = args.out or Path(os.environ.get("OUT_HTML", "revenue-today.html"))
    out_path.parent.mkdir(parents=True, exist_ok=True)

    now_epoch = int(time.time())
    if not args.force:
        prev_epoch = read_meta_int(out_path, "updated-epoch")
        if prev_epoch is not None and (now_epoch - prev_epoch) < MIN_REFRESH_INTERVAL_SEC:
            print(f"SKIP: last pulse update was {now_epoch - prev_epoch}s ago (< {MIN_REFRESH_INTERVAL_SEC}s throttle).")
            return 0

    report_password = require_env("REPORT_PASSWORD")
    if len(report_password) < 6:
        raise RuntimeError("REPORT_PASSWORD must be at least 6 characters long.")

    now_samara = dt.datetime.now(SAMARA_TZ)
    today = now_samara.date()
    yesterday = today - dt.timedelta(days=1)
    now_slot = f"{now_samara.hour:02d}:{'00' if now_samara.minute < 30 else '30'}"

    print(
        f"Intraday pulse v3 run: today={today.isoformat()} yesterday={yesterday.isoformat()} "
        f"samara_time={now_samara.strftime('%H:%M')} now_slot={now_slot}"
    )

    all_rows: list[dict] = []
    warnings: list[str] = []
    contours_ok: list[str] = []
    for contour_name, env_prefix in (("fuji", "IIKO_FUJI"), ("sakura", "IIKO_SAKURA")):
        cfg = resolve_iiko_env(env_prefix)
        if cfg is None:
            warnings.append(f"Контур {contour_name} недоступен")
            print(f"SKIP {contour_name}: credentials not configured")
            continue
        try:
            c_rows, tel = fetch_contour_sales_detailed(contour_name, cfg[0], cfg[1], cfg[2], yesterday, today)
            all_rows.extend(c_rows)
            contours_ok.append(contour_name)
            print(
                f"OK {contour_name}: rows={tel['rows']} elapsed={tel['elapsed_s']}s "
                f"schema={tel['schema']} min15={tel['has_min15']} has_30_slot={tel['has_30_slot']} pay_types={tel['has_pay_types']}"
            )
        except Exception as exc:
            warnings.append(f"Контур {contour_name} временно недоступен")
            print(f"WARN {contour_name}: {_redact(str(exc), ())}")

    if not contours_ok:
        raise RuntimeError("No iikoChain contours succeeded — aborting without overwriting existing report.")

    in_work_rows: list[dict] = []
    try:
        in_work_rows, pg_tel = fetch_in_work_deliveries()
        if pg_tel.get("status") == "ok":
            print(f"OK pg_deliveries: rows={pg_tel['rows']} elapsed={pg_tel['elapsed_s']}s")
        else:
            print("SKIP pg_deliveries: FUJI_PG_* not configured")
    except Exception as exc:
        warnings.append("Заказы в работе временно недоступны")
        print(f"WARN pg_deliveries: {_redact(str(exc), ())}")

    today_data = aggregate_day_v3(all_rows, today.isoformat(), in_work_rows=in_work_rows)
    yesterday_data = aggregate_day_v3(all_rows, yesterday.isoformat(), in_work_rows=None)

    # Safe public telemetry ONLY (NO sums, NO average checks, NO department names, NO exact order counts)
    t_sum = today_data["summary"]["total"]
    t_fj_pts = sum(1 for p in today_data["split"] if p["c"] == "fuji" and (p["rev"] > 0 or p["o_rev"] > 0))
    t_sk_pts = sum(1 for p in today_data["split"] if p["c"] == "sakura" and p["rev"] > 0)
    t_merged_pts = len(today_data["merged"])
    hh_closed = sorted(t_sum["sc"].keys(), key=lambda s: OP_SLOT_INDEX.get(s, 99))
    has_30 = any(s.endswith(":30") for s in hh_closed)
    iw_pts_cnt = sum(1 for p in today_data["merged"] if p["o_rev"] > 0 or p["o_cnt"] > 0)
    print(
        f"TELEMETRY today={today.isoformat()}: "
        f"has_today_revenue={t_sum['rev'] > 0} "
        f"fuji_points={t_fj_pts} sakura_points={t_sk_pts} merged_points={t_merged_pts} "
        f"half_hours_closed_cnt={len(hh_closed)} has_30_slot={has_30} "
        f"in_work_orders_present={t_sum['open_cnt'] > 0} in_work_points_cnt={iw_pts_cnt}"
    )

    payload = {
        "meta": {
            "today": today.isoformat(),
            "yesterday": yesterday.isoformat(),
            "updated_samara": now_samara.strftime("%d.%m.%Y %H:%M"),
            "now_slot": now_slot,
            "contours_ok": contours_ok,
            "warnings": warnings,
            "version": TEMPLATE_VERSION,
        },
        "days": {
            "today": today_data,
            "yesterday": yesterday_data,
        },
    }

    canonical = json.dumps(payload, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    digest_basis = json.dumps(
        {
            "today": payload["meta"]["today"],
            "yesterday": payload["meta"]["yesterday"],
            "contours_ok": contours_ok,
            "days": payload["days"],
        },
        ensure_ascii=False,
        separators=(",", ":"),
    ).encode("utf-8")
    digest = compute_digest(digest_basis, report_password)

    existing_digest = read_existing_digest(out_path)
    if not args.force and existing_digest == digest:
        print(f"UNCHANGED: pulse v3 digest matches existing {out_path}")
        return 0

    enc_obj = encrypt_payload(canonical, report_password)
    html = render_encrypted_html(enc_obj, digest, now_epoch)
    dept_names = list({r["dept"] for r in all_rows} | {r["point_title"] for r in all_rows} | {w["point_title"] for w in in_work_rows})
    verify_encryption_and_no_leak(html, report_password, dept_names)

    out_path.write_text(html, encoding="utf-8")
    print(f"WROTE encrypted pulse v3 HTML: {out_path} ({out_path.stat().st_size:,} bytes, digest={digest[:12]}...)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
