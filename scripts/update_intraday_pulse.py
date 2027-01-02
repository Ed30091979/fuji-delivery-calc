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

TEMPLATE_VERSION = "fuji-pulse-enc-v2.1"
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
    """Convert iiko CloseTime.Minutes15 / OpenTime.Minutes15 string to HH:00 or HH:30."""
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
        ["OpenDate.Typed", "Department", "Department.Code", "OrderType", "PayTypes.Combo", "OpenTime.Minutes15", "CloseTime.Minutes15", "HourOpen", "HourClose", "Storned"],
        ["OpenDate.Typed", "Department", "Department.Code", "OrderType", "OpenTime.Minutes15", "CloseTime.Minutes15", "HourOpen", "HourClose", "Storned"],
        ["OpenDate.Typed", "Department", "Department.Code", "OrderType", "HourOpen", "HourClose", "Storned"],
        ["OpenDate.Typed", "Department", "OrderType", "HourOpen", "HourClose", "Storned"],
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
            raw_m15_open = item.get("OpenTime.Minutes15")
            raw_m15_close = item.get("CloseTime.Minutes15")
            slot_open = normalize_half_hour(raw_m15_open, item.get("HourOpen"))
            slot_close = normalize_half_hour(raw_m15_close, item.get("HourClose"))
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
                    "s_open": slot_open,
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
        "disc": Decimal("0"),
        "open_rev": Decimal("0"),
        "open_cnt": 0,
        "stages": {"kitchen": [Decimal("0"), 0], "waiting": [Decimal("0"), 0], "onway": [Decimal("0"), 0], "delivered": [Decimal("0"), 0]},
        "ch": defaultdict(Decimal),
        "sc": defaultdict(Decimal),        # closed slot -> rev
        "sc_fuji": defaultdict(Decimal),
        "sc_sakura": defaultdict(Decimal),
        "sc_chk": defaultdict(int),
        "so": defaultdict(Decimal),        # open slot -> rev
        "so_fuji": defaultdict(Decimal),
        "so_sakura": defaultdict(Decimal),
        "so_chk": defaultdict(int),
        "has_fuji": False,
        "has_sakura": False,
    }


def _compact_slot_dict(d: dict) -> dict:
    return {k: _d2f(v) for k, v in d.items() if v != 0}


def _compact_chk_dict(d: dict) -> dict:
    return {k: int(v) for k, v in d.items() if v != 0}


def aggregate_day_v2(all_rows: list[dict], day_str: str, in_work_rows: list[dict] | None = None) -> dict:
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
            "so": defaultdict(lambda: [Decimal("0"), 0]),
            "ch": defaultdict(lambda: [Decimal("0"), 0]),
            "ot": defaultdict(lambda: [Decimal("0"), 0]),
            "pg": defaultdict(lambda: [Decimal("0"), 0]),
            "pc": defaultdict(lambda: [Decimal("0"), 0]),
        }
        for c in ("total", "fuji", "sakura")
    }

    for r in all_rows:
        if r["day"] != day_str:
            continue
        is_closed = bool(r["s_close"])
        is_storned = r["storned"]
        if not is_closed:
            continue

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
            slot["disc"] += r["disc"]
            slot["ch"][r["channel"]] += r["rev"]
            if c_key == "fuji":
                slot["rev_fuji"] += r["rev"]
                slot["has_fuji"] = True
            else:
                slot["rev_sakura"] += r["rev"]
                slot["has_sakura"] = True

            if r["s_close"]:
                slot["sc"][r["s_close"]] += r["rev"]
                if c_key == "fuji":
                    slot["sc_fuji"][r["s_close"]] += r["rev"]
                else:
                    slot["sc_sakura"][r["s_close"]] += r["rev"]
            if r["s_open"]:
                slot["so"][r["s_open"]] += r["rev"]
                if c_key == "fuji":
                    slot["so_fuji"][r["s_open"]] += r["rev"]
                else:
                    slot["so_sakura"][r["s_open"]] += r["rev"]

            if not is_storned:
                if c_key == "fuji":
                    slot["checks_fuji"] += r["checks"]
                    slot["checks"] += r["checks"]
                    if r["s_close"]:
                        slot["sc_chk"][r["s_close"]] += r["checks"]
                    if r["s_open"]:
                        slot["so_chk"][r["s_open"]] += r["checks"]
                else:
                    slot["checks_sakura"] += r["checks"]
                    if target_map is split:
                        slot["checks"] += r["checks"]
                        if r["s_close"]:
                            slot["sc_chk"][r["s_close"]] += r["checks"]
                        if r["s_open"]:
                            slot["so_chk"][r["s_open"]] += r["checks"]

        for sk in ("total", c_key):
            b = summary[sk]
            b["rev"] += r["rev"]
            b["gross"] += r["gross"]
            b["disc"] += r["disc"]
            b["ch"][r["channel"]][0] += r["rev"]
            b["ot"][r["order_type"]][0] += r["rev"]
            b["pg"][r["pay_group"]][0] += r["rev"]
            b["pc"][r["pay_combo"]][0] += r["rev"]
            if r["s_close"]:
                b["sc"][r["s_close"]][0] += r["rev"]
            if r["s_open"]:
                b["so"][r["s_open"]][0] += r["rev"]
            if not is_storned and (sk != "total" or c_key == "fuji"):
                b["checks"] += r["checks"]
                b["ch"][r["channel"]][1] += r["checks"]
                b["ot"][r["order_type"]][1] += r["checks"]
                b["pg"][r["pay_group"]][1] += r["checks"]
                b["pc"][r["pay_combo"]][1] += r["checks"]
                if r["s_close"]:
                    b["sc"][r["s_close"]][1] += r["checks"]
                if r["s_open"]:
                    b["so"][r["s_open"]][1] += r["checks"]

    # Merge live in-progress deliveries (Fuji contour + total)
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
                    "disc": _d2f(slot["disc"]),
                    "o_rev": _d2f(slot["open_rev"]),
                    "o_cnt": int(slot["open_cnt"]),
                    "st": {k: [_d2f(v[0]), int(v[1])] for k, v in slot["stages"].items() if v[1] > 0},
                    "ch": {
                        "d": _d2f(slot["ch"].get("Доставка", Decimal("0"))),
                        "p": _d2f(slot["ch"].get("Самовывоз", Decimal("0"))),
                        "z": _d2f(slot["ch"].get("Зал", Decimal("0"))),
                    },
                    "sc": _compact_slot_dict(slot["sc"]),
                    "scf": _compact_slot_dict(slot["sc_fuji"]),
                    "scs": _compact_slot_dict(slot["sc_sakura"]),
                    "scc": _compact_chk_dict(slot["sc_chk"]),
                    "so": _compact_slot_dict(slot["so"]),
                    "sof": _compact_slot_dict(slot["so_fuji"]),
                    "sos": _compact_slot_dict(slot["so_sakura"]),
                    "soc": _compact_chk_dict(slot["so_chk"]),
                }
            )
        items.sort(key=lambda x: (-(x["rev"] + x["o_rev"]), -x["rev"], x["t"]))
        return items

    sum_out = {}
    for sk, b in summary.items():
        ch_rows = []
        for ch_name in ("Доставка", "Самовывоз", "Зал"):
            v = b["ch"].get(ch_name)
            if v and (v[0] != 0 or v[1] != 0):
                ch_rows.append([ch_name, _d2f(v[0]), int(v[1])])
        ot_rows = sorted([[k, _d2f(v[0]), int(v[1])] for k, v in b["ot"].items() if v[0] != 0 or v[1] != 0], key=lambda x: -x[1])
        pg_rows = sorted([[k, _d2f(v[0]), int(v[1])] for k, v in b["pg"].items() if v[0] != 0 or v[1] != 0], key=lambda x: -x[1])
        pc_rows = sorted([[k, _d2f(v[0]), int(v[1])] for k, v in b["pc"].items() if v[0] != 0 or v[1] != 0], key=lambda x: -x[1])
        sum_out[sk] = {
            "rev": _d2f(b["rev"]),
            "gross": _d2f(b["gross"]),
            "disc": _d2f(b["disc"]),
            "checks": int(b["checks"]),
            "open_rev": _d2f(b["open_rev"]),
            "open_cnt": int(b["open_cnt"]),
            "stages": {k: [_d2f(v[0]), int(v[1])] for k, v in b["stages"].items()},
            "sc": {k: [_d2f(v[0]), int(v[1])] for k, v in b["sc"].items() if v[0] != 0 or v[1] != 0},
            "so": {k: [_d2f(v[0]), int(v[1])] for k, v in b["so"].items() if v[0] != 0 or v[1] != 0},
            "ch": ch_rows,
            "ot": ot_rows,
            "pg": pg_rows,
            "pc": pc_rows,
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
            raise RuntimeError("Self-check FAIL: plaintext department name leaked outside ENC_PAYLOAD")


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
<meta name="viewport" content="width=device-width,initial-scale=1">
<meta name="robots" content="noindex, nofollow">
<meta name="data-digest" content="{digest}">
<meta name="updated-epoch" content="{updated_epoch}">
<title>Фуджи — пульс выручки сегодня</title>
<style>
  :root {{
    --bg: #edf2f3;
    --surface: #ffffff;
    --ink: #192d37;
    --dark: #133e39;
    --primary: #245d56;
    --head-bg: #e8f1ef;
    --head-ink: #214a43;
    --total-bg: #eef4f3;
    --ytd-bg: #dceae7;
    --border: #d5e1df;
    --border-strong: #84a59e;
    --muted: #4b626c;
    --accent-soft: #eef6f4;
    --warn: #8a5314;
    --warn-bg: #fdf4e4;
    --warn-border: #e7c589;
  }}
  * {{ box-sizing: border-box; }}
  html {{
    background: var(--bg);
    color: var(--ink);
    font: 13px/1.33 'Segoe UI', -apple-system, BlinkMacSystemFont, Arial, sans-serif;
  }}
  body {{ margin: 0; padding: 10px 12px 22px; }}
  #auth-gate {{
    min-height: calc(100vh - 28px);
    display: flex;
    align-items: center;
    justify-content: center;
    padding: 12px;
  }}
  #auth-gate.hidden {{ display: none; }}
  .auth-card {{
    width: 100%;
    max-width: 410px;
    background: var(--surface);
    border-top: 5px solid var(--primary);
    box-shadow: 0 4px 20px rgba(19, 62, 57, 0.11);
    padding: 26px 26px 22px;
  }}
  .auth-kicker {{
    font-size: 11px;
    font-weight: 700;
    letter-spacing: 0.06em;
    text-transform: uppercase;
    color: var(--primary);
    margin-bottom: 5px;
  }}
  .auth-title {{ font-size: 20px; font-weight: 700; color: var(--dark); margin: 0 0 6px; line-height: 1.2; }}
  .auth-sub {{ font-size: 12.2px; color: var(--muted); margin: 0 0 16px; line-height: 1.4; }}
  .auth-label {{ display: block; font-size: 11.5px; font-weight: 600; color: var(--head-ink); margin-bottom: 5px; }}
  .auth-input {{
    width: 100%; padding: 9px 11px; border: 1px solid var(--border-strong);
    border-radius: 5px; font: 14px/1.3 'Segoe UI', Arial, sans-serif; color: var(--ink); background: #fbfdfd;
  }}
  .auth-input:focus {{ outline: none; border-color: var(--primary); box-shadow: 0 0 0 3px rgba(36, 93, 86, 0.14); }}
  .auth-row {{ display: flex; align-items: center; gap: 8px; margin: 11px 0 14px; font-size: 12px; color: var(--muted); }}
  .auth-row label {{ display: inline-flex; align-items: center; gap: 6px; cursor: pointer; user-select: none; }}
  .auth-btn {{
    width: 100%; border: 0; border-radius: 5px; background: var(--primary); color: #fff;
    font: 700 13px/1.2 'Segoe UI', Arial, sans-serif; padding: 10px 14px; cursor: pointer;
  }}
  .auth-btn:hover {{ background: var(--dark); }}
  .auth-btn:disabled {{ opacity: 0.65; cursor: wait; }}
  .auth-err {{
    display: none; margin-top: 11px; padding: 8px 10px; border-radius: 4px;
    background: #fdf0f0; border: 1px solid #ecc7c7; color: #8b2020; font-size: 12px;
  }}
  .auth-err.visible {{ display: block; }}
  .auth-foot {{
    margin-top: 14px; padding-top: 10px; border-top: 1px solid var(--border);
    font-size: 10.8px; color: var(--muted); line-height: 1.35;
  }}

  main#app {{
    display: none;
    max-width: 1580px;
    margin: 0 auto;
    background: var(--surface);
    border-top: 5px solid var(--primary);
    box-shadow: 0 2px 12px rgba(19, 62, 57, 0.08);
    padding: 13px 16px 14px;
  }}
  main#app.visible {{ display: block; }}
  .top-row {{
    display: flex; align-items: flex-start; justify-content: space-between;
    gap: 10px; flex-wrap: wrap; border-bottom: 1px solid var(--border); padding-bottom: 9px;
  }}
  .kicker {{
    display: flex; align-items: center; gap: 7px; font-size: 10.8px; font-weight: 700;
    letter-spacing: 0.06em; text-transform: uppercase; color: var(--primary); margin-bottom: 2px;
  }}
  .live-dot {{
    display: inline-block; width: 8px; height: 8px; border-radius: 50%;
    background: #2b9c75; box-shadow: 0 0 0 3px rgba(43, 156, 117, 0.22);
  }}
  .live-dot.idle {{ background: #9aaeb3; box-shadow: none; }}
  h1 {{ font-size: 19px; line-height: 1.15; color: var(--dark); margin: 0 0 2px; font-weight: 700; }}
  .sub {{ font-size: 11.2px; color: var(--muted); margin: 0; }}
  .controls {{ display: flex; flex-wrap: wrap; gap: 6px; align-items: center; justify-content: flex-end; }}
  .seg-wrap {{
    display: flex; align-items: center; gap: 2px; background: var(--accent-soft);
    border: 1px solid var(--border); border-radius: 6px; padding: 2px;
  }}
  .seg-btn {{
    border: 0; background: transparent; color: var(--head-ink);
    font: 600 10.8px/1.15 'Segoe UI', Arial, sans-serif;
    padding: 5px 7.5px; border-radius: 4px; cursor: pointer; white-space: nowrap;
  }}
  .seg-btn:hover {{ background: rgba(36, 93, 86, 0.09); }}
  .seg-btn.active {{ background: var(--primary); color: #fff; }}
  .nav-btn {{
    display: inline-flex; align-items: center; gap: 4px;
    border: 1px solid var(--border-strong); background: #fff; color: var(--head-ink);
    font: 600 10.8px/1.15 'Segoe UI', Arial, sans-serif;
    padding: 5.5px 8.5px; border-radius: 6px; cursor: pointer; white-space: nowrap; text-decoration: none;
  }}
  .nav-btn:hover {{ background: #f2f7f6; border-color: var(--primary); color: var(--dark); }}

  .kpi-strip {{
    display: grid; grid-template-columns: repeat(5, minmax(0, 1fr));
    gap: 8px; margin: 11px 0 11px;
  }}
  .kpi {{
    border: 1px solid var(--border); border-left: 3.5px solid var(--primary);
    background: #fbfdfd; padding: 7px 10px;
  }}
  .kpi.dark {{ border-left-color: var(--dark); background: #f1f7f5; }}
  .kpi.warn {{ border-left-color: #d4933b; background: #fffaf2; }}
  .kpi-lbl {{
    font-size: 9.8px; color: var(--muted); text-transform: uppercase;
    letter-spacing: 0.03em; font-weight: 700; margin-bottom: 2px;
  }}
  .kpi-val {{
    font-size: 17.5px; font-weight: 700; color: var(--dark);
    font-variant-numeric: tabular-nums; line-height: 1.15;
  }}
  .kpi-val.small {{ font-size: 14px; }}
  .kpi-sub {{
    font-size: 10.3px; color: var(--muted); margin-top: 2px;
    font-variant-numeric: tabular-nums; line-height: 1.28;
  }}
  .notice {{
    display: none; margin: 0 0 10px; padding: 7px 10px; border-radius: 4px;
    background: var(--warn-bg); border: 1px solid var(--warn-border); color: var(--warn); font-size: 11.6px;
  }}
  .notice.visible {{ display: block; }}

  .card {{ border: 1px solid var(--border); background: #fff; margin-bottom: 11px; }}
  .card-head {{
    display: flex; align-items: center; justify-content: space-between; gap: 8px; flex-wrap: wrap;
    background: #f3f8f7; border-bottom: 1px solid var(--border);
    padding: 5.5px 10px; font-size: 11.8px; font-weight: 700; color: var(--dark);
  }}
  .card-meta {{ font-size: 10.5px; font-weight: 600; color: var(--muted); font-variant-numeric: tabular-nums; }}
  .tbl-wrap {{ overflow-x: auto; -webkit-overflow-scrolling: touch; }}

  /* Matrix table with sticky left summary columns */
  table.mx {{
    width: 100%; border-collapse: separate; border-spacing: 0;
    font-variant-numeric: tabular-nums; font-size: 10.6px; line-height: 1.22;
  }}
  table.mx th, table.mx td {{
    padding: 4px 6px;
    border-right: 1px solid #e1ebe8;
    border-bottom: 1px solid #e1ebe8;
    text-align: right;
    white-space: nowrap;
    background: #fff;
  }}
  table.mx thead th {{
    background: var(--head-bg); color: var(--head-ink);
    font-size: 10px; font-weight: 700; text-align: center;
    border-bottom: 1.5px solid var(--primary);
    padding: 4.5px 5px;
    position: sticky; top: 0; z-index: 3;
  }}
  table.mx thead th.cur-col {{ background: #cde5df; color: var(--dark); }}
  table.mx .st-idx {{ position: sticky; left: 0; z-index: 4; min-width: 28px; width: 28px; text-align: center; color: #6c828a; }}
  table.mx .st-name {{ position: sticky; left: 28px; z-index: 4; min-width: 195px; max-width: 215px; text-align: left; overflow: hidden; text-overflow: ellipsis; }}
  table.mx .st-closed {{ position: sticky; left: 223px; z-index: 4; min-width: 68px; width: 68px; font-weight: 700; color: var(--dark); background: #f4f9f8; }}
  table.mx .st-work {{ position: sticky; left: 291px; z-index: 4; min-width: 66px; width: 66px; color: var(--warn); background: #fffaf2; }}
  table.mx .st-tot {{ position: sticky; left: 357px; z-index: 4; min-width: 68px; width: 68px; font-weight: 700; color: var(--dark); background: #e8f1ef; }}
  table.mx .st-chk {{ position: sticky; left: 425px; z-index: 4; min-width: 52px; width: 52px; color: var(--muted); border-right: 2px solid var(--border-strong); background: #f8fbfb; }}
  table.mx thead th.st-idx,
  table.mx thead th.st-name,
  table.mx thead th.st-closed,
  table.mx thead th.st-work,
  table.mx thead th.st-tot,
  table.mx thead th.st-chk {{
    z-index: 6; background: #dfece9; color: var(--dark);
  }}
  table.mx tbody tr.top-total td {{
    background: #dceae7; font-weight: 700; color: var(--dark);
    border-bottom: 1.5px solid var(--primary);
  }}
  table.mx tbody tr.top-total td.st-work {{ background: #f9ebd2; color: var(--warn); }}
  table.mx tbody tr.sub-total td {{
    background: #e9f2f0; font-weight: 700; color: var(--dark);
    border-top: 1.5px solid var(--border-strong);
  }}
  table.mx tbody tr.sub-total.sakura td {{ background: #fbf2e3; color: #7a4b12; }}
  table.mx tbody tr.cum-row td {{
    background: #f0f6f5; font-weight: 600; color: var(--head-ink);
    border-bottom: 1.5px solid var(--primary);
  }}
  table.mx tbody tr.pt-row:hover td.val-cell {{ box-shadow: inset 0 0 0 1px rgba(19, 62, 57, 0.3); }}
  table.mx tbody td.empty {{ color: #bdccc9; text-align: center; }}
  table.mx tbody td.cur-col {{ box-shadow: inset 0 0 0 1px rgba(36, 93, 86, 0.25); }}
  .pill {{
    display: inline-block; font-size: 8.8px; font-weight: 700; padding: 0 3.5px;
    border-radius: 3px; margin-left: 4px; vertical-align: middle; line-height: 1.35;
  }}
  .pill.both {{ color: #133e39; background: #cfe6e0; }}
  .pill.fuji {{ color: #214a43; background: #e8f1ef; }}
  .pill.sakura {{ color: #7a4b12; background: #faefd9; }}
  .tiny-cnt {{ font-size: 9px; color: #947244; margin-left: 2px; font-weight: 400; }}

  /* Standard summary tables */
  table.std {{
    width: 100%; border-collapse: collapse; font-variant-numeric: tabular-nums;
    font-size: 11px; line-height: 1.25;
  }}
  table.std th, table.std td {{
    padding: 4.5px 7px; border-bottom: 1px solid var(--border);
    border-right: 1px solid #e7efed; text-align: right; white-space: nowrap;
  }}
  table.std th:last-child, table.std td:last-child {{ border-right: 0; }}
  table.std thead th {{
    background: var(--head-bg); color: var(--head-ink); font-size: 10px;
    font-weight: 700; border-bottom: 1.5px solid var(--primary);
  }}
  table.std th.left, table.std td.left {{ text-align: left; }}
  table.std th.center, table.std td.center {{ text-align: center; }}
  table.std tbody tr.cur-row td {{ background: #eef6f4; font-weight: 600; }}
  table.std tbody tr.total-row td {{
    background: var(--ytd-bg); font-weight: 700; color: var(--dark);
    border-top: 1.5px solid var(--primary); border-bottom: 0;
  }}
  .bar-cell {{ min-width: 90px; width: 22%; }}
  .bar-track {{ width: 100%; height: 9px; background: #eaf1ef; border-radius: 2px; overflow: hidden; }}
  .bar-fill {{ height: 100%; background: linear-gradient(90deg, #5eb09c 0%, #245d56 100%); border-radius: 2px; }}
  .bar-fill.ch-del {{ background: #245d56; }}
  .bar-fill.ch-pic {{ background: #5a9c8f; }}
  .bar-fill.ch-zal {{ background: #d4933b; }}

  .bottom-grid {{
    display: grid; grid-template-columns: 1.45fr 1fr; gap: 11px; align-items: start;
  }}
  .side-stack {{ display: flex; flex-direction: column; gap: 11px; }}
  .sub-list {{
    padding: 5px 9px 7px; border-top: 1px dashed var(--border);
    font-size: 10.4px; color: var(--muted); display: flex; flex-wrap: wrap; gap: 5px 12px;
  }}
  .sub-list b {{ color: var(--dark); font-variant-numeric: tabular-nums; }}
  .empty-state {{ padding: 16px; text-align: center; color: var(--muted); font-size: 11.8px; }}
  .refresh-hint {{ font-size: 10.2px; color: #2b7a69; font-weight: 600; }}
  footer {{
    display: flex; align-items: center; justify-content: space-between; gap: 10px; flex-wrap: wrap;
    border-top: 1px solid var(--border); margin-top: 6px; padding-top: 7px;
    font-size: 10.3px; color: var(--muted);
  }}
  code {{ font-family: Consolas, 'Courier New', monospace; font-size: 0.94em; background: #f0f5f4; padding: 0 3px; border-radius: 3px; }}

  @media (max-width: 1120px) {{
    .kpi-strip {{ grid-template-columns: repeat(3, minmax(0, 1fr)); }}
    .bottom-grid {{ grid-template-columns: 1fr; }}
  }}
  @media (max-width: 720px) {{
    body {{ padding: 5px; }}
    main#app {{ padding: 9px; }}
    .kpi-strip {{ grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 6px; }}
    .kpi-val {{ font-size: 15px; }}
    table.mx .st-name {{ min-width: 140px; max-width: 145px; left: 28px; }}
    table.mx .st-closed {{ left: 168px; min-width: 58px; width: 58px; }}
    table.mx .st-work {{ left: 226px; min-width: 54px; width: 54px; }}
    table.mx .st-tot {{ left: 280px; min-width: 58px; width: 58px; }}
    table.mx .st-chk {{ left: 338px; min-width: 44px; width: 44px; }}
  }}
</style>
</head>
<body>

<section id="auth-gate" aria-label="Вход в отчёт">
  <form class="auth-card" id="auth-form" autocomplete="off">
    <div class="auth-kicker">Фуджи · Закрытый отчёт</div>
    <h2 class="auth-title">Пульс выручки сегодня</h2>
    <p class="auth-sub">Итоги по получасам и точкам (Фуджи + Сакура) + реальные заказы в работе. Обновление каждые 30 минут (10:00–01:30 Самара).</p>
    <label class="auth-label" for="pw-input">Пароль доступа</label>
    <input class="auth-input" id="pw-input" type="password" placeholder="Введите пароль" autocomplete="current-password" required>
    <div class="auth-row">
      <label><input type="checkbox" id="pw-remember" checked> Запомнить на этом устройстве</label>
    </div>
    <button class="auth-btn" id="auth-submit" type="submit">Открыть отчёт</button>
    <div class="auth-err" id="auth-err" role="alert"></div>
    <div class="auth-foot">Данные зашифрованы AES-256-GCM и расшифровываются только в вашем браузере.</div>
  </form>
</section>

<main id="app">
  <header class="top-row">
    <div>
      <div class="kicker">
        <span class="live-dot" id="live-dot"></span>
        <span id="kicker-text">Фуджи + Сакура · Оперативный пульс дня</span>
      </div>
      <h1 id="main-title">Выручка сегодня по получасам и точкам</h1>
      <p class="sub" id="subtitle"></p>
    </div>
    <div class="controls" aria-label="Параметры отображения">
      <div class="seg-wrap" role="group" aria-label="День">
        <button type="button" class="seg-btn active" data-day="today" id="btn-today">Сегодня</button>
        <button type="button" class="seg-btn" data-day="yesterday" id="btn-yesterday">Вчера</button>
      </div>
      <div class="seg-wrap" role="group" aria-label="Объединение Фуджи и Сакуры">
        <button type="button" class="seg-btn active" data-pmode="merged">Вместе (Ф+С)</button>
        <button type="button" class="seg-btn" data-pmode="split">Разбить Ф / С</button>
      </div>
      <div class="seg-wrap" role="group" aria-label="Контур">
        <button type="button" class="seg-btn active" data-contour="total">Вся сеть</button>
        <button type="button" class="seg-btn" data-contour="fuji">Фуджи</button>
        <button type="button" class="seg-btn" data-contour="sakura">Сакура</button>
      </div>
      <div class="seg-wrap" role="group" aria-label="Шаг времени">
        <button type="button" class="seg-btn active" data-step="30">30 мин</button>
        <button type="button" class="seg-btn" data-step="60">1 час</button>
      </div>
      <div class="seg-wrap" role="group" aria-label="Единицы">
        <button type="button" class="seg-btn active" data-unit="ths">тыс. ₽</button>
        <button type="button" class="seg-btn" data-unit="mln">млн ₽</button>
      </div>
      <button type="button" class="nav-btn" id="refresh-btn" title="Проверить наличие более свежего снимка">↻ Обновить</button>
      <a class="nav-btn" href="revenue-matrix-2026.html">← Матрица по дням</a>
      <button type="button" class="nav-btn" id="logout-btn" title="Очистить сохранённый пароль">Выйти</button>
    </div>
  </header>

  <div class="notice" id="notice-bar"></div>
  <section class="kpi-strip" id="kpi-strip" aria-label="Ключевые показатели"></section>

  <section class="card">
    <div class="card-head">
      <span id="mx-title">Точки × Получасы + Итого</span>
      <div style="display:flex;align-items:center;gap:8px;flex-wrap:wrap">
        <div class="seg-wrap" role="group" aria-label="Время чека">
          <button type="button" class="seg-btn active" data-tmode="close">По закрытию (касса)</button>
          <button type="button" class="seg-btn" data-tmode="open">По открытию (заказ)</button>
        </div>
        <span class="card-meta" id="mx-meta"></span>
      </div>
    </div>
    <div class="tbl-wrap" id="mx-root"></div>
  </section>

  <div class="bottom-grid">
    <section class="card" style="margin-bottom:0">
      <div class="card-head">
        <span id="slot-title">Итоги по получасам (вся сеть)</span>
        <span class="card-meta" id="slot-meta"></span>
      </div>
      <div class="tbl-wrap" id="slot-root"></div>
    </section>

    <div class="side-stack">
      <section class="card" style="margin-bottom:0">
        <div class="card-head">
          <span>Каналы продаж (закрытые чеки)</span>
          <span class="card-meta" id="channels-meta"></span>
        </div>
        <div class="tbl-wrap" id="channels-root"></div>
        <div class="sub-list" id="ordertypes-root"></div>
      </section>

      <section class="card" style="margin-bottom:0">
        <div class="card-head">
          <span>Типы оплат</span>
          <span class="card-meta" id="payments-meta"></span>
        </div>
        <div class="tbl-wrap" id="payments-root"></div>
        <div class="sub-list" id="paycombos-root"></div>
      </section>
    </div>
  </div>

  <footer>
    <div id="footer-left"></div>
    <div id="footer-right">Закрытые чеки: <code>iikoChain API</code> (Фуджи + Сакура) · В работе: <code>public.deliveries</code> (<code>fuji_new</code>, онлайн) · Ср. чек сети = (Фуджи + Сакура) / чеки Фуджи · автопроверка каждые 2 мин</div>
  </footer>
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
  function fmtRub(v) {{
    return Math.round(v).toLocaleString('ru-RU').replace(/\\u00a0/g, ' ') + ' ₽';
  }}
  function fmtInt(v) {{
    return Math.round(v).toLocaleString('ru-RU').replace(/\\u00a0/g, ' ');
  }}
  function fmtDateRu(iso) {{
    const p = iso.split('-');
    return p[2] + '.' + p[1] + '.' + p[0];
  }}
  function weekdayName(iso) {{
    const d = new Date(iso + 'T12:00:00Z');
    return ['Вс', 'Пн', 'Вт', 'Ср', 'Чт', 'Пт', 'Сб'][d.getUTCDay()];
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
  const OP_HOURS = [];
  for (let h = 9; h < 24; h++) OP_HOURS.push(String(h).padStart(2, '0') + ':00');
  for (let h = 0; h < 9; h++) OP_HOURS.push(String(h).padStart(2, '0') + ':00');

  function bucketOf(slot, step) {{
    if (!slot) return '';
    return step === '60' ? (slot.slice(0, 2) + ':00') : slot;
  }}
  function slotRangeLabel(bucket, step) {{
    const h = bucket.slice(0, 2);
    if (step === '60') return h + ':00–' + h + ':59';
    return bucket.endsWith(':30') ? (h + ':30–' + h + ':59') : (h + ':00–' + h + ':29');
  }}
  function lerpHeat(v, maxV) {{
    if (!v || v <= 0 || !maxV || maxV <= 0) return '';
    const t = Math.min(1, v / maxV);
    const r = Math.round(255 + (145 - 255) * t);
    const g = Math.round(255 + (205 - 255) * t);
    const b = Math.round(255 + (190 - 255) * t);
    return 'background:rgb(' + r + ',' + g + ',' + b + ')';
  }}

  const state = {{
    dayKey: 'today',
    pmode: 'merged',   // merged | split
    contour: 'total',  // total | fuji | sakura
    step: '30',        // 30 | 60
    unit: 'ths',       // ths | mln
    tmode: 'close',    // close | open
  }};
  let activePayload = null;
  let lastCheckMsg = '';

  function fmtVal(v, kind) {{
    if (state.unit === 'mln') {{
      const dec = kind === 'kpi' ? 2 : (kind === 'cell' ? 3 : 2);
      return (v / 1e6).toLocaleString('ru-RU', {{ minimumFractionDigits: dec, maximumFractionDigits: dec }});
    }}
    return Math.round(v / 1000).toLocaleString('ru-RU').replace(/\\u00a0/g, ' ');
  }}
  function unitTag() {{
    return state.unit === 'mln' ? 'млн ₽' : 'тыс. ₽';
  }}

  function aggregatePtBuckets(mapObj, step) {{
    const out = {{}};
    if (!mapObj) return out;
    for (const [k, v] of Object.entries(mapObj)) {{
      const bk = bucketOf(k, step);
      out[bk] = (out[bk] || 0) + v;
    }}
    return out;
  }}

  function renderAll() {{
    if (!activePayload) return;
    const META = activePayload.meta;
    const dayObj = activePayload.days[state.dayKey];
    const dayIso = state.dayKey === 'today' ? META.today : META.yesterday;
    const isToday = state.dayKey === 'today';
    const u = unitTag();
    const sum = dayObj.summary[state.contour];
    const sumAll = dayObj.summary.total;
    const sumF = dayObj.summary.fuji;
    const sumS = dayObj.summary.sakura;

    document.getElementById('btn-today').textContent = 'Сегодня ' + fmtDateRu(META.today).slice(0, 5);
    document.getElementById('btn-yesterday').textContent = 'Вчера ' + fmtDateRu(META.yesterday).slice(0, 5);

    const liveDot = document.getElementById('live-dot');
    liveDot.classList.toggle('idle', !(isToday && (sum.rev > 0 || sum.open_rev > 0)));
    document.getElementById('kicker-text').textContent =
      (isToday ? 'Фуджи + Сакура · Пульс дня (обновление 30 мин)' : 'Фуджи + Сакура · Вчерашний день') +
      ' · ' + weekdayName(dayIso);
    document.getElementById('main-title').textContent =
      'Выручка за ' + fmtDateRu(dayIso) + ' (' + weekdayName(dayIso) + ')';

    const srcSub = 'снимок ' + META.updated_samara + ' Самара · точек: ' +
      (state.pmode === 'merged' ? dayObj.merged.length : dayObj.split.length) +
      (lastCheckMsg ? (' · ' + lastCheckMsg) : '');
    document.getElementById('subtitle').textContent = srcSub;

    const noticeBar = document.getElementById('notice-bar');
    const notices = [];
    if (META.warnings && META.warnings.length) notices.push(META.warnings.join(' · '));
    if (isToday && sum.rev === 0 && sum.open_rev === 0) {{
      notices.push('За сегодня (' + fmtDateRu(dayIso) + ') пока нет заказов. Посмотрите вкладку «Вчера».');
    }}
    if (notices.length) {{
      noticeBar.textContent = notices.join(' ');
      noticeBar.classList.add('visible');
    }} else {{
      noticeBar.classList.remove('visible');
    }}

    // Pick rows according to pmode + contour
    const rawPts = state.pmode === 'merged' ? dayObj.merged : dayObj.split;
    const pts = rawPts.filter(p => {{
      if (state.contour === 'total') return true;
      if (state.pmode === 'split') return p.c === state.contour;
      // merged mode + contour filter
      if (state.contour === 'fuji') return p.rf > 0 || p.o_rev > 0;
      return p.rs > 0;
    }});

    const slotField = state.tmode === 'open' ? 'so' : 'sc';
    const orderList = state.step === '60' ? OP_HOURS : OP_SLOTS;

    // Determine visible active time buckets
    const activeSet = new Set();
    for (const p of pts) {{
      const sMap = state.pmode === 'merged' && state.contour === 'fuji'
        ? p[slotField + 'f']
        : (state.pmode === 'merged' && state.contour === 'sakura' ? p[slotField + 's'] : p[slotField]);
      for (const [sl, val] of Object.entries(sMap || {{}})) {{
        if (val > 0) activeSet.add(bucketOf(sl, state.step));
      }}
    }}
    let firstBi = -1, lastBi = -1;
    for (let i = 0; i < orderList.length; i++) {{
      if (activeSet.has(orderList[i])) {{
        if (firstBi === -1) firstBi = i;
        lastBi = i;
      }}
    }}
    const buckets = firstBi === -1 ? [] : orderList.slice(firstBi, lastBi + 1);
    const curSlot = bucketOf(META.now_slot, state.step);

    // KPIs
    const avgChk = sum.checks > 0 ? sum.rev / sum.checks : 0;
    const stg = sum.stages || {{}};
    const stgTxt = isToday && sum.open_cnt > 0
      ? ('кухня ' + ((stg.kitchen && stg.kitchen[1]) || 0) +
         ' · полка ' + ((stg.waiting && stg.waiting[1]) || 0) +
         ' · путь ' + ((stg.onway && stg.onway[1]) || 0) +
         ' · у кл. ' + ((stg.delivered && stg.delivered[1]) || 0))
      : (isToday ? 'все заказы закрыты' : 'в архиве дня не считается');

    const chMap = {{}};
    for (const r of sum.ch) chMap[r[0]] = r;
    const dPct = sum.rev > 0 ? Math.round(((chMap['Доставка'] ? chMap['Доставка'][1] : 0) / sum.rev) * 100) : 0;
    const pPct = sum.rev > 0 ? Math.round(((chMap['Самовывоз'] ? chMap['Самовывоз'][1] : 0) / sum.rev) * 100) : 0;
    const zPct = sum.rev > 0 ? Math.max(0, 100 - dPct - pPct) : 0;

    let ncRev = 0, cashRev = 0, mixRev = 0;
    for (const r of sum.pg) {{
      if (r[0] === 'Безналичные') ncRev += r[1];
      else if (r[0] === 'Наличные') cashRev += r[1];
      else if (r[0] === 'Смешанная') mixRev += r[1];
    }}
    const ncPct = sum.rev > 0 ? Math.round(((ncRev + mixRev * 0.5) / sum.rev) * 100) : 0;

    // Last active bucket value
    const lastB = buckets.length ? buckets[buckets.length - 1] : '';
    const sumBuckets = aggregatePtBuckets(
      Object.fromEntries(Object.entries(sum[slotField] || {{}}).map(([k, v]) => [k, v[0]])),
      state.step
    );
    const sumBucketChks = aggregatePtBuckets(
      Object.fromEntries(Object.entries(sum[slotField] || {{}}).map(([k, v]) => [k, v[1]])),
      state.step
    );
    const lastBVal = lastB ? (sumBuckets[lastB] || 0) : 0;
    const lastBChk = lastB ? (sumBucketChks[lastB] || 0) : 0;

    const closedSub = state.contour === 'total'
      ? ('Фуджи ' + fmtVal(sumF.rev, 'kpi') + ' + Сакура ' + fmtVal(sumS.rev, 'kpi') + ' ' + u + ' · ' + fmtInt(sum.checks) + ' чек. · ср. ' + fmtRub(avgChk))
      : (fmtInt(sum.checks) + ' чек. · ср. чек ' + fmtRub(avgChk));

    const kpis = [
      {{
        cls: 'dark',
        lbl: 'Закрыто в кассе',
        val: fmtVal(sum.rev, 'kpi') + ' ' + u,
        sub: closedSub,
      }},
      {{
        cls: sum.open_rev > 0 ? 'warn' : '',
        lbl: 'В работе (доставка онлайн)',
        val: fmtVal(sum.open_rev, 'kpi') + ' ' + u,
        sub: (sum.open_cnt > 0 ? (fmtInt(sum.open_cnt) + ' зак. · ') : '') + stgTxt,
      }},
      {{
        cls: 'dark',
        lbl: 'Всего (закрыто + в работе)',
        val: fmtVal(sum.rev + sum.open_rev, 'kpi') + ' ' + u,
        sub: fmtInt(sum.checks + sum.open_cnt) + ' заказов · каналы ' + dPct + '/' + pPct + '/' + zPct + '%',
      }},
      {{
        cls: '',
        lbl: 'Последний интервал ' + (lastB ? slotRangeLabel(lastB, state.step) : ''),
        val: lastB ? (fmtVal(lastBVal, 'kpi') + ' ' + u) : '—',
        sub: lastB ? (fmtInt(lastBChk) + ' чек. · шаг ' + (state.step === '30' ? '30 мин' : '1 час')) : 'нет данных',
      }},
      {{
        cls: '',
        lbl: 'Оплаты и скидки',
        val: sum.pg.length ? ('Безнал ' + ncPct + '%') : '—',
        sub: 'Нал: ' + fmtVal(cashRev) + ' ' + u + ' · скидки: ' + fmtVal(sum.disc) + ' ' + u,
        small: true,
      }},
    ];
    document.getElementById('kpi-strip').innerHTML = kpis.map(k =>
      '<div class="kpi ' + k.cls + '">' +
        '<div class="kpi-lbl">' + esc(k.lbl) + '</div>' +
        '<div class="kpi-val' + (k.small ? ' small' : '') + '">' + esc(k.val) + '</div>' +
        '<div class="kpi-sub">' + esc(k.sub) + '</div>' +
      '</div>'
    ).join('');

    // Build main matrix: Points x Half-hours (or Hours) + Totals
    const modeLabel = state.pmode === 'merged' ? 'Фуджи + Сакура вместе' : 'Фуджи и Сакура раздельно';
    const stepLabel = state.step === '30' ? 'получасам (30 мин)' : 'часам';
    document.getElementById('mx-title').textContent = 'Точки × по ' + stepLabel + ' + Итого (' + modeLabel + ')';
    document.getElementById('mx-meta').textContent = u + ' · ' + pts.length + ' строк · прокрутка вправо →';

    if (!pts.length) {{
      document.getElementById('mx-root').innerHTML = '<div class="empty-state">За выбранный день данных пока нет.</div>';
    }} else {{
      // Compute bucket totals and max cell for heatmap
      const totBucket = {{}};
      const fujiBucket = {{}};
      const sakuraBucket = {{}};
      let totClosed = 0, totWork = 0, totWorkCnt = 0, totChk = 0;
      let fClosed = 0, fWork = 0, fWorkCnt = 0, fChk = 0;
      let sClosed = 0, sChk = 0;
      let maxCell = 0;

      const preparedPts = pts.map(p => {{
        const useRf = (state.pmode === 'merged' && state.contour === 'fuji');
        const useRs = (state.pmode === 'merged' && state.contour === 'sakura');
        const pClosed = useRf ? p.rf : (useRs ? p.rs : p.rev);
        const pChk = useRf ? p.cf : (useRs ? p.cs : p.chk);
        const pWork = useRs ? 0 : p.o_rev;
        const pWorkCnt = useRs ? 0 : p.o_cnt;
        const sMap = useRf ? p[slotField + 'f'] : (useRs ? p[slotField + 's'] : p[slotField]);
        const bVals = aggregatePtBuckets(sMap, state.step);
        const bfVals = aggregatePtBuckets(p[slotField + 'f'], state.step);
        const bsVals = aggregatePtBuckets(p[slotField + 's'], state.step);

        totClosed += pClosed; totWork += pWork; totWorkCnt += pWorkCnt;
        if (state.contour === 'sakura') totChk += pChk;
        else if (p.c !== 'sakura') totChk += (state.pmode === 'merged' ? p.cf : pChk);
        if (p.c === 'sakura') {{ sClosed += p.rs || p.rev; sChk += p.cs || p.chk; }}
        else if (p.c === 'fuji') {{ fClosed += p.rf || p.rev; fWork += p.o_rev; fWorkCnt += p.o_cnt; fChk += p.cf || p.chk; }}
        else {{
          fClosed += p.rf; fWork += p.o_rev; fWorkCnt += p.o_cnt; fChk += p.cf;
          sClosed += p.rs; sChk += p.cs;
        }}

        for (const b of buckets) {{
          const v = bVals[b] || 0;
          if (v > maxCell) maxCell = v;
          totBucket[b] = (totBucket[b] || 0) + v;
          if (state.pmode === 'split') {{
            if (p.c === 'sakura') sakuraBucket[b] = (sakuraBucket[b] || 0) + v;
            else fujiBucket[b] = (fujiBucket[b] || 0) + v;
          }}
        }}
        return {{ p, pClosed, pChk, pWork, pWorkCnt, bVals, bfVals, bsVals }};
      }});
      preparedPts.sort((a, b) => (b.pClosed + b.pWork) - (a.pClosed + a.pWork) || b.pClosed - a.pClosed || a.p.t.localeCompare(b.p.t));

      let thead = '<tr>' +
        '<th class="st-idx">#</th>' +
        '<th class="st-name">Точка</th>' +
        '<th class="st-closed">Закрыто</th>' +
        '<th class="st-work">В работе</th>' +
        '<th class="st-tot">Всего</th>' +
        '<th class="st-chk" title="Закрытые чеки Фуджи (без дублирования баром Сакура). Ср. чек = (Фуджи + Сакура) / чеки Фуджи">Чеков</th>';
      for (const b of buckets) {{
        const isCur = isToday && b === curSlot;
        thead += '<th class="' + (isCur ? 'cur-col' : '') + '" title="' + esc(slotRangeLabel(b, state.step)) + '">' + b + '</th>';
      }}
      thead += '</tr>';

      // Top pinned total row
      const totAvgTip = totChk > 0 ? ('Закрытые чеки Фуджи · ср. чек (Ф+С)/Ф: ' + fmtRub(totClosed / totChk)) : '';
      let tbody = '<tr class="top-total">' +
        '<td class="st-idx">Σ</td>' +
        '<td class="st-name">ИТОГО (' + preparedPts.length + ')</td>' +
        '<td class="st-closed" title="' + esc(fmtRub(totClosed)) + '">' + fmtVal(totClosed) + '</td>' +
        '<td class="st-work" title="' + esc(fmtRub(totWork) + ' (' + totWorkCnt + ' зак.)') + '">' + (totWork > 0 ? (fmtVal(totWork) + '<span class="tiny-cnt">' + totWorkCnt + '</span>') : '—') + '</td>' +
        '<td class="st-tot" title="' + esc(fmtRub(totClosed + totWork)) + '">' + fmtVal(totClosed + totWork) + '</td>' +
        '<td class="st-chk" title="' + esc(totAvgTip) + '">' + fmtInt(totChk) + '</td>';
      for (const b of buckets) {{
        const v = totBucket[b] || 0;
        const isCur = isToday && b === curSlot;
        tbody += '<td class="' + (isCur ? 'cur-col' : '') + '" title="' + esc(slotRangeLabel(b, state.step) + ': ' + fmtRub(v)) + '">' + (v > 0 ? fmtVal(v, 'cell') : '·') + '</td>';
      }}
      tbody += '</tr>';

      // Point rows
      preparedPts.forEach((item, idx) => {{
        const p = item.p;
        const pillCls = p.c === 'both' ? 'both' : (p.c === 'sakura' ? 'sakura' : 'fuji');
        const pillTxt = p.c === 'both' ? 'Ф+С' : (p.c === 'sakura' ? 'С' : 'Ф');
        const nameTip = p.t + (p.c === 'both' ? (' · Фуджи: ' + fmtRub(p.rf) + ' + Сакура: ' + fmtRub(p.rs)) : '');
        const stTip = p.st ? Object.entries({{ kitchen: 'кухня', waiting: 'полка', onway: 'путь', delivered: 'у кл.' }})
          .filter(([k]) => p.st[k])
          .map(([k, lbl]) => lbl + ' ' + p.st[k][1] + ' (' + fmtRub(p.st[k][0]) + ')').join(', ') : '';

        const chkTip = item.pChk > 0
          ? ('Закрытые чеки' + (p.c === 'both' ? ' Фуджи' : '') + ' · ср. чек' + (p.c === 'both' ? ' (Ф+С)/Ф' : '') + ': ' + fmtRub(item.pClosed / item.pChk) + (p.c === 'both' && p.cs > 0 ? (' · + чеков бара Сакура: ' + p.cs) : ''))
          : '';
        tbody += '<tr class="pt-row">' +
          '<td class="st-idx">' + (idx + 1) + '</td>' +
          '<td class="st-name" title="' + esc(nameTip) + '"><b>' + esc(p.t) + '</b><span class="pill ' + pillCls + '">' + pillTxt + '</span></td>' +
          '<td class="st-closed" title="' + esc(fmtRub(item.pClosed)) + '">' + (item.pClosed > 0 ? fmtVal(item.pClosed) : '—') + '</td>' +
          '<td class="st-work" title="' + esc(stTip || fmtRub(item.pWork)) + '">' + (item.pWork > 0 ? (fmtVal(item.pWork) + '<span class="tiny-cnt">' + item.pWorkCnt + '</span>') : '—') + '</td>' +
          '<td class="st-tot" title="' + esc(fmtRub(item.pClosed + item.pWork)) + '">' + fmtVal(item.pClosed + item.pWork) + '</td>' +
          '<td class="st-chk" title="' + esc(chkTip) + '">' + (item.pChk > 0 ? fmtInt(item.pChk) : '—') + '</td>';

        for (const b of buckets) {{
          const v = item.bVals[b] || 0;
          const isCur = isToday && b === curSlot;
          if (v > 0) {{
            const bTip = p.t + ' · ' + slotRangeLabel(b, state.step) + ': ' + fmtRub(v) +
              (p.c === 'both' ? (' (Ф ' + fmtRub(item.bfVals[b] || 0) + ' + С ' + fmtRub(item.bsVals[b] || 0) + ')') : '');
            tbody += '<td class="val-cell' + (isCur ? ' cur-col' : '') + '" style="' + lerpHeat(v, maxCell) + '" title="' + esc(bTip) + '">' + fmtVal(v, 'cell') + '</td>';
          }} else {{
            tbody += '<td class="empty' + (isCur ? ' cur-col' : '') + '">·</td>';
          }}
        }}
        tbody += '</tr>';
      }});

      // Split mode contour subtotals
      if (state.pmode === 'split' && state.contour === 'total') {{
        tbody += '<tr class="sub-total">' +
          '<td class="st-idx">Ф</td><td class="st-name">Итого Фуджи</td>' +
          '<td class="st-closed">' + fmtVal(fClosed) + '</td>' +
          '<td class="st-work">' + (fWork > 0 ? (fmtVal(fWork) + '<span class="tiny-cnt">' + fWorkCnt + '</span>') : '—') + '</td>' +
          '<td class="st-tot">' + fmtVal(fClosed + fWork) + '</td>' +
          '<td class="st-chk">' + fmtInt(fChk) + '</td>' +
          buckets.map(b => '<td>' + (fujiBucket[b] ? fmtVal(fujiBucket[b], 'cell') : '·') + '</td>').join('') +
        '</tr>';
        tbody += '<tr class="sub-total sakura">' +
          '<td class="st-idx">С</td><td class="st-name">Итого Сакура</td>' +
          '<td class="st-closed">' + fmtVal(sClosed) + '</td>' +
          '<td class="st-work">—</td>' +
          '<td class="st-tot">' + fmtVal(sClosed) + '</td>' +
          '<td class="st-chk">' + fmtInt(sChk) + '</td>' +
          buckets.map(b => '<td>' + (sakuraBucket[b] ? fmtVal(sakuraBucket[b], 'cell') : '·') + '</td>').join('') +
        '</tr>';
      }}

      // Bottom cumulative row
      let cum = 0;
      tbody += '<tr class="cum-row">' +
        '<td class="st-idx">↗</td>' +
        '<td class="st-name">Накопительно (закрыто)</td>' +
        '<td class="st-closed">' + fmtVal(totClosed) + '</td>' +
        '<td class="st-work">' + (totWork > 0 ? fmtVal(totWork) : '—') + '</td>' +
        '<td class="st-tot">' + fmtVal(totClosed + totWork) + '</td>' +
        '<td class="st-chk">' + fmtInt(totChk) + '</td>';
      for (const b of buckets) {{
        cum += totBucket[b] || 0;
        tbody += '<td title="' + esc('К концу ' + slotRangeLabel(b, state.step) + ': ' + fmtRub(cum)) + '">' + fmtVal(cum, 'cell') + '</td>';
      }}
      tbody += '</tr>';

      document.getElementById('mx-root').innerHTML = '<table class="mx"><thead>' + thead + '</thead><tbody>' + tbody + '</tbody></table>';
    }}

    // Compact summary table: Half-hours (Fuji + Sakura + Total + Cumulative)
    document.getElementById('slot-title').textContent = state.step === '30'
      ? 'Итоги по получасам (Фуджи + Сакура)'
      : 'Итоги по часам (Фуджи + Сакура)';
    document.getElementById('slot-meta').textContent = (state.tmode === 'open' ? 'по открытию' : 'по закрытию') + ' · ' + u;
    if (!buckets.length) {{
      document.getElementById('slot-root').innerHTML = '<div class="empty-state">Нет данных по интервалам.</div>';
    }} else {{
      const fB = aggregatePtBuckets(Object.fromEntries(Object.entries(sumF[slotField] || {{}}).map(([k, v]) => [k, v[0]])), state.step);
      const sB = aggregatePtBuckets(Object.fromEntries(Object.entries(sumS[slotField] || {{}}).map(([k, v]) => [k, v[0]])), state.step);
      const tB = aggregatePtBuckets(Object.fromEntries(Object.entries(sum[slotField] || {{}}).map(([k, v]) => [k, v[0]])), state.step);
      const tC = aggregatePtBuckets(Object.fromEntries(Object.entries(sum[slotField] || {{}}).map(([k, v]) => [k, v[1]])), state.step);
      const maxB = Math.max(...buckets.map(b => tB[b] || 0), 1);
      let cumS = 0, totF_s = 0, totS_s = 0, totT_s = 0, totC_s = 0;
      const rowsHtml = buckets.map(b => {{
        const fv = state.contour === 'sakura' ? 0 : (fB[b] || 0);
        const sv = state.contour === 'fuji' ? 0 : (sB[b] || 0);
        const tv = tB[b] || 0;
        const tc = tC[b] || 0;
        cumS += tv; totF_s += fv; totS_s += sv; totT_s += tv; totC_s += tc;
        const pct = Math.max(0, Math.round(tv / maxB * 100));
        const isCur = isToday && b === curSlot;
        return '<tr class="' + (isCur ? 'cur-row' : '') + '">' +
          '<td class="center">' + slotRangeLabel(b, state.step) + (isCur ? ' •' : '') + '</td>' +
          '<td class="bar-cell"><div class="bar-track"><div class="bar-fill" style="width:' + pct + '%"></div></div></td>' +
          '<td>' + (fv > 0 ? fmtVal(fv) : '—') + '</td>' +
          '<td>' + (sv > 0 ? fmtVal(sv) : '—') + '</td>' +
          '<td title="' + esc(fmtRub(tv)) + '"><b>' + (tv > 0 ? fmtVal(tv) : '—') + '</b></td>' +
          '<td>' + fmtVal(cumS) + '</td>' +
          '<td>' + (tc > 0 ? fmtInt(tc) : '—') + '</td>' +
          '<td>' + (tc > 0 ? fmtRub(tv / tc) : '—') + '</td>' +
        '</tr>';
      }}).join('') +
      '<tr class="total-row">' +
        '<td class="center">Итого</td><td></td>' +
        '<td>' + fmtVal(totF_s) + '</td>' +
        '<td>' + fmtVal(totS_s) + '</td>' +
        '<td>' + fmtVal(totT_s) + '</td>' +
        '<td>' + fmtVal(cumS) + '</td>' +
        '<td>' + fmtInt(totC_s) + '</td>' +
        '<td>' + (totC_s > 0 ? fmtRub(totT_s / totC_s) : '—') + '</td>' +
      '</tr>';
      document.getElementById('slot-root').innerHTML =
        '<table class="std"><thead><tr>' +
          '<th class="center">Интервал</th><th class="left">Темп</th>' +
          '<th>Фуджи</th><th>Сакура</th><th>Итого</th><th>Накоп.</th><th>Чеков</th><th>Ср. чек</th>' +
        '</tr></thead><tbody>' + rowsHtml + '</tbody></table>';
    }}

    // Channels
    document.getElementById('channels-meta').textContent = u;
    if (!sum.ch.length) {{
      document.getElementById('channels-root').innerHTML = '<div class="empty-state">Нет данных.</div>';
      document.getElementById('ordertypes-root').innerHTML = '';
    }} else {{
      const chColors = {{ 'Доставка': 'ch-del', 'Самовывоз': 'ch-pic', 'Зал': 'ch-zal' }};
      const chHtml = sum.ch.map(c => {{
        const share = sum.rev > 0 ? (c[1] / sum.rev * 100) : 0;
        const avg = c[2] > 0 ? fmtRub(c[1] / c[2]) : '—';
        return '<tr>' +
          '<td class="left"><b>' + esc(c[0]) + '</b></td>' +
          '<td class="bar-cell"><div class="bar-track"><div class="bar-fill ' + (chColors[c[0]] || '') + '" style="width:' + Math.round(share) + '%"></div></div></td>' +
          '<td>' + fmtVal(c[1]) + '</td>' +
          '<td>' + share.toLocaleString('ru-RU', {{ minimumFractionDigits: 1, maximumFractionDigits: 1 }}) + '%</td>' +
          '<td>' + fmtInt(c[2]) + '</td>' +
          '<td>' + avg + '</td>' +
        '</tr>';
      }}).join('');
      document.getElementById('channels-root').innerHTML =
        '<table class="std"><thead><tr><th class="left">Канал</th><th class="left">Доля</th><th>Выручка</th><th>%</th><th>Чеков</th><th>Ср. чек</th></tr></thead><tbody>' + chHtml + '</tbody></table>';
      document.getElementById('ordertypes-root').innerHTML = sum.ot.map(o =>
        '<span>' + esc(o[0]) + ': <b>' + fmtVal(o[1]) + ' ' + u + '</b> (' + fmtInt(o[2]) + ')</span>'
      ).join('');
    }}

    // Payments
    document.getElementById('payments-meta').textContent = u;
    if (!sum.pg.length) {{
      document.getElementById('payments-root').innerHTML = '<div class="empty-state">Нет данных.</div>';
      document.getElementById('paycombos-root').innerHTML = '';
    }} else {{
      const pgHtml = sum.pg.map(p => {{
        const share = sum.rev > 0 ? (p[1] / sum.rev * 100) : 0;
        return '<tr>' +
          '<td class="left"><b>' + esc(p[0]) + '</b></td>' +
          '<td class="bar-cell"><div class="bar-track"><div class="bar-fill" style="width:' + Math.round(share) + '%"></div></div></td>' +
          '<td>' + fmtVal(p[1]) + '</td>' +
          '<td>' + share.toLocaleString('ru-RU', {{ minimumFractionDigits: 1, maximumFractionDigits: 1 }}) + '%</td>' +
          '<td>' + fmtInt(p[2]) + '</td>' +
        '</tr>';
      }}).join('');
      document.getElementById('payments-root').innerHTML =
        '<table class="std"><thead><tr><th class="left">Группа оплаты</th><th class="left">Доля</th><th>Выручка</th><th>%</th><th>Чеков</th></tr></thead><tbody>' + pgHtml + '</tbody></table>';
      document.getElementById('paycombos-root').innerHTML = sum.pc.slice(0, 6).map(p =>
        '<span>' + esc(p[0]) + ': <b>' + fmtVal(p[1]) + ' ' + u + '</b></span>'
      ).join('');
    }}

    document.getElementById('footer-left').innerHTML =
      '<span>Обновлено ' + esc(META.updated_samara) + ' Самара · ' +
      'закрытые чеки: <code>iikoChain</code> (Фуджи + Сакура) · в работе: <code>public.deliveries</code> · AES-256-GCM</span>';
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
      if (!dm) return;
      const newDigest = dm[1];
      if (newDigest === currentDigest) {{
        if (manual) {{
          const now = new Date();
          lastCheckMsg = 'актуально на ' + String(now.getHours()).padStart(2, '0') + ':' + String(now.getMinutes()).padStart(2, '0');
          renderAll();
        }}
        return;
      }}
      const em = text.match(/let\\s+currentEnc\\s*=\\s*(\\{{"v":1,.*?\\}});/);
      if (!em) return;
      const newEnc = JSON.parse(em[1]);
      const newPayload = await decryptObj(newEnc, sessionPassword);
      currentEnc = newEnc;
      currentDigest = newDigest;
      activePayload = newPayload;
      lastCheckMsg = 'данные обновлены';
      renderAll();
    }} catch (e) {{
      // silent background check failure
    }} finally {{
      if (manual) btn.textContent = '↻ Обновить';
    }}
  }}

  document.querySelectorAll('.seg-btn[data-day], .seg-btn[data-pmode], .seg-btn[data-contour], .seg-btn[data-step], .seg-btn[data-unit], .seg-btn[data-tmode]').forEach(btn => {{
    btn.addEventListener('click', () => {{
      const key = btn.dataset.day ? 'dayKey'
        : (btn.dataset.pmode ? 'pmode'
        : (btn.dataset.contour ? 'contour'
        : (btn.dataset.step ? 'step'
        : (btn.dataset.unit ? 'unit' : 'tmode'))));
      state[key] = btn.dataset.day || btn.dataset.pmode || btn.dataset.contour || btn.dataset.step || btn.dataset.unit || btn.dataset.tmode;
      btn.parentElement.querySelectorAll('.seg-btn').forEach(b => b.classList.remove('active'));
      btn.classList.add('active');
      renderAll();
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
    authSubmit.textContent = 'Расшифровка…';
    try {{
      const payload = await decryptObj(currentEnc, password);
      sessionPassword = password;
      activePayload = payload;
      if (save) {{
        try {{ localStorage.setItem(STORAGE_KEY, password); }} catch (e) {{}}
      }} else {{
        try {{ localStorage.removeItem(STORAGE_KEY); }} catch (e) {{}}
      }}
      authGate.classList.add('hidden');
      appEl.classList.add('visible');
      renderAll();
      setInterval(() => checkForUpdate(false), 120000);
    }} catch (err) {{
      if (isAuto) {{
        try {{ localStorage.removeItem(STORAGE_KEY); }} catch (e) {{}}
      }}
      if (err && err.message === 'NO_WEBCRYPTO') {{
        showErr('Браузер заблокировал Web Crypto API. Откройте страницу по HTTPS.');
      }} else {{
        showErr(isAuto ? 'Сохранённый пароль больше не подходит.' : 'Неверный пароль. Проверьте раскладку.');
      }}
    }} finally {{
      authSubmit.disabled = false;
      authSubmit.textContent = 'Открыть отчёт';
    }}
  }}

  authForm.addEventListener('submit', e => {{
    e.preventDefault();
    const pw = pwInput.value;
    if (!pw) return;
    tryUnlock(pw, pwRemember.checked, false);
  }});

  let savedPw = null;
  try {{ savedPw = localStorage.getItem(STORAGE_KEY); }} catch (e) {{}}
  if (savedPw) {{
    tryUnlock(savedPw, true, true);
  }} else {{
    pwInput.focus();
  }}
}})();
</script>
</body>
</html>
"""


def main() -> int:
    parser = argparse.ArgumentParser(description="Build encrypted Fuji intraday revenue pulse HTML (v2).")
    parser.add_argument("--out", type=Path, help="Output HTML path (defaults to OUT_HTML env or revenue-today.html).")
    parser.add_argument("--force", action="store_true", help="Bypass 10-minute throttle and unchanged digest guard.")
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
        f"Intraday pulse v2 run: today={today.isoformat()} yesterday={yesterday.isoformat()} "
        f"samara_time={now_samara.strftime('%H:%M')} now_slot={now_slot}"
    )

    all_rows: list[dict] = []
    warnings: list[str] = []
    contours_ok: list[str] = []
    for contour_name, env_prefix in (("fuji", "IIKO_FUJI"), ("sakura", "IIKO_SAKURA")):
        cfg = resolve_iiko_env(env_prefix)
        if cfg is None:
            warnings.append(f"Контур {contour_name} не настроен")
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
            warnings.append(f"Ошибка опроса {contour_name}")
            print(f"WARN {contour_name}: {_redact(str(exc), ())}")

    if not contours_ok:
        raise RuntimeError("No iikoChain contours succeeded — aborting without overwriting existing report.")

    in_work_rows: list[dict] = []
    try:
        in_work_rows, pg_tel = fetch_in_work_deliveries()
        if pg_tel.get("status") == "ok":
            print(f"OK pg_deliveries: rows={pg_tel['rows']} elapsed={pg_tel['elapsed_s']}s")
        else:
            warnings.append("Заказы в работе не подключены (нет FUJI_PG_*)")
            print("SKIP pg_deliveries: FUJI_PG_* not configured")
    except Exception as exc:
        warnings.append("Ошибка чтения заказов в работе из fuji_new")
        print(f"WARN pg_deliveries: {_redact(str(exc), ())}")

    today_data = aggregate_day_v2(all_rows, today.isoformat(), in_work_rows=in_work_rows)
    yesterday_data = aggregate_day_v2(all_rows, yesterday.isoformat(), in_work_rows=None)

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
        print(f"UNCHANGED: pulse v2 digest matches existing {out_path}")
        return 0

    enc_obj = encrypt_payload(canonical, report_password)
    html = render_encrypted_html(enc_obj, digest, now_epoch)
    dept_names = list({r["dept"] for r in all_rows} | {r["point_title"] for r in all_rows} | {w["point_title"] for w in in_work_rows})
    verify_encryption_and_no_leak(html, report_password, dept_names)

    out_path.write_text(html, encoding="utf-8")
    print(f"WROTE encrypted pulse v2 HTML: {out_path} ({out_path.stat().st_size:,} bytes, digest={digest[:12]}...)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
