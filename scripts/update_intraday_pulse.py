#!/usr/bin/env python3
"""Fetch intraday Fuji/Sakura sales from iikoChain API (read-only),
encrypt payload with AES-256-GCM, and emit a self-contained
password-protected one-page HTML pulse report for GitHub Pages.

SECURITY: This script runs in a PUBLIC GitHub repository.
Never print revenue amounts, average checks, department names,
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

TEMPLATE_VERSION = "fuji-pulse-enc-v1"
PBKDF2_ITERATIONS = 600_000
SAMARA_TZ = ZoneInfo("Europe/Samara")
MIN_REFRESH_INTERVAL_SEC = 600  # 10 minutes guard against burst triggers

# Operational day hour ordering: 09..23, then 00..08
OP_HOUR_ORDER = [f"{h:02d}" for h in range(9, 24)] + [f"{h:02d}" for h in range(0, 9)]
OP_HOUR_INDEX = {h: i for i, h in enumerate(OP_HOUR_ORDER)}


def require_env(name: str) -> str:
    val = os.environ.get(name, "").strip()
    if not val:
        raise RuntimeError(f"Missing required environment variable: {name}")
    return val


def _redact(text: str, secrets: tuple[str, ...]) -> str:
    for s in secrets:
        if s:
            text = text.replace(s, "[redacted]")
    # Do not leak long server payloads or accidental numbers/names into public CI logs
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


def is_holiday(d: dt.date) -> bool:
    return (d.month == 1 and d.day == 1) or (d.month == 12 and d.day == 31)


def choose_benchmark_date(target: dt.date) -> dt.date:
    cand = target - dt.timedelta(days=7)
    if is_holiday(cand):
        cand = target - dt.timedelta(days=14)
    return cand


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
            "карт",
            "card",
            "безнал",
            "онлайн",
            "online",
            "сбп",
            "qr",
            "эквайр",
            "перевод",
            "сайт",
            "приложен",
            "сертификат",
            "бонус",
            "сбер",
            "тиньк",
            "альфа",
            "оплат",
            "терминал",
        )
    )
    if has_cash and has_noncash:
        return "Смешанная"
    if has_cash:
        return "Наличные"
    if has_noncash:
        return "Безналичные"
    return "Безналичные"


def _post_olap_once(base_url: str, key: str, secrets: tuple[str, ...], olap_cfg: dict) -> dict:
    olap_url = f"{base_url}/resto/api/v2/reports/olap?{urllib.parse.urlencode({'key': key})}"
    req = urllib.request.Request(
        olap_url,
        data=json.dumps(olap_cfg).encode("utf-8"),
        headers={"Content-Type": "application/json", "Accept": "application/json"},
        method="POST",
    )
    with urllib.request.urlopen(req, timeout=90) as resp:
        return json.loads(resp.read().decode("utf-8", errors="replace"))


def fetch_contour_sales_detailed(
    contour_name: str,
    base_url: str,
    login: str,
    pass_sha1: str,
    date_ranges: list[tuple[dt.date, dt.date]],
) -> tuple[list[dict], dict]:
    """Single auth -> OLAP POST(s) -> logout session for one iikoChain contour.

    Returns (normalized_rows, safe_telemetry).
    """
    base_url = base_url.rstrip("/")
    secrets = (pass_sha1,)
    auth_qs = urllib.parse.urlencode({"login": login, "pass": pass_sha1})
    auth_url = f"{base_url}/resto/api/auth?{auth_qs}"
    key = ""
    try:
        with urllib.request.urlopen(urllib.request.Request(auth_url, method="GET"), timeout=30) as resp:
            key = resp.read().decode("utf-8", errors="replace").strip()
    except urllib.error.HTTPError as exc:
        body = _redact(exc.read().decode("utf-8", errors="replace"), secrets)
        raise RuntimeError(f"{contour_name} auth HTTP {exc.code}: {body}") from None
    except Exception as exc:
        raise RuntimeError(f"{contour_name} auth error: {_redact(str(exc), secrets)}") from None

    if not key:
        raise RuntimeError(f"{contour_name} auth returned empty session key")
    secrets = (pass_sha1, key)

    field_candidates = [
        ["OpenDate.Typed", "Department", "OrderType", "PayTypes.Combo", "HourOpen", "HourClose", "Storned"],
        ["OpenDate.Typed", "Department", "OrderType", "HourOpen", "HourClose", "Storned"],
        ["OpenDate.Typed", "Department", "OrderType", "HourOpen", "HourClose"],
    ]

    rows_out: list[dict] = []
    used_schema_idx = -1
    t0 = time.monotonic()
    try:
        for d_from, d_to in date_ranges:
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
                    raw = _post_olap_once(base_url, key, secrets, olap_cfg)
                    used_schema_idx = max(used_schema_idx, idx)
                    if idx > 0:
                        print(f"{contour_name}: fell back to OLAP schema #{idx + 1} for {d_from}..{d_to}")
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

            data_rows = raw.get("data", []) if isinstance(raw, dict) else []
            for item in data_rows:
                day_str = str(item.get("OpenDate.Typed", ""))[:10]
                if not day_str:
                    continue
                dept = str(item.get("Department", "") or "").strip() or "(без точки)"
                order_type = str(item.get("OrderType", "") or "").strip() or "(не указан)"
                pay_combo = str(item.get("PayTypes.Combo", "") or "").strip() if "PayTypes.Combo" in item else ""
                h_open = normalize_hour(item.get("HourOpen"))
                h_close = normalize_hour(item.get("HourClose"))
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
                        "order_type": order_type,
                        "channel": map_channel(order_type),
                        "pay_combo": pay_combo or "(не указано)",
                        "pay_group": map_pay_group(pay_combo),
                        "h_open": h_open,
                        "h_close": h_close,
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
    schema_label = f"v{used_schema_idx + 1}" if used_schema_idx >= 0 else "none"
    telemetry = {
        "rows": len(rows_out),
        "elapsed_s": elapsed,
        "schema": schema_label,
        "has_pay_types": used_schema_idx == 0,
    }
    return rows_out, telemetry


def _new_bucket() -> dict:
    return {
        "rev": Decimal("0"),
        "gross": Decimal("0"),
        "disc": Decimal("0"),
        "checks": 0,
        "open_rev": Decimal("0"),
        "open_checks": 0,
        "hours_close": {h: [Decimal("0"), 0] for h in OP_HOUR_ORDER},
        "hours_open": {h: [Decimal("0"), 0] for h in OP_HOUR_ORDER},
        "channels": defaultdict(lambda: [Decimal("0"), 0, Decimal("0"), 0]),  # rev, checks, open_rev, open_checks
        "order_types": defaultdict(lambda: [Decimal("0"), 0]),
        "pay_groups": defaultdict(lambda: [Decimal("0"), 0]),
        "pay_combos": defaultdict(lambda: [Decimal("0"), 0]),
        "depts": defaultdict(
            lambda: {
                "contour": "",
                "rev": Decimal("0"),
                "checks": 0,
                "open_rev": Decimal("0"),
                "open_checks": 0,
                "disc": Decimal("0"),
                "channels": defaultdict(Decimal),
            }
        ),
    }


def _d2f(v: Decimal) -> float:
    return round(float(v), 2)


def aggregate_day(all_rows: list[dict], day_str: str) -> dict:
    buckets = {
        "total": _new_bucket(),
        "fuji": _new_bucket(),
        "sakura": _new_bucket(),
    }
    for r in all_rows:
        if r["day"] != day_str:
            continue
        is_closed = bool(r["h_close"])
        is_storned = r["storned"]
        c_key = r["contour"]
        for key in ("total", c_key):
            b = buckets[key]
            d_slot = b["depts"][r["dept"]]
            d_slot["contour"] = c_key

            if is_closed:
                b["rev"] += r["rev"]
                b["gross"] += r["gross"]
                b["disc"] += r["disc"]
                d_slot["rev"] += r["rev"]
                d_slot["disc"] += r["disc"]
                ch_slot = b["channels"][r["channel"]]
                ch_slot[0] += r["rev"]
                d_slot["channels"][r["channel"]] += r["rev"]
                ot_slot = b["order_types"][r["order_type"]]
                ot_slot[0] += r["rev"]
                pg_slot = b["pay_groups"][r["pay_group"]]
                pg_slot[0] += r["rev"]
                pc_slot = b["pay_combos"][r["pay_combo"]]
                pc_slot[0] += r["rev"]

                if not is_storned:
                    b["checks"] += r["checks"]
                    d_slot["checks"] += r["checks"]
                    ch_slot[1] += r["checks"]
                    ot_slot[1] += r["checks"]
                    pg_slot[1] += r["checks"]
                    pc_slot[1] += r["checks"]

                if r["h_close"] in b["hours_close"]:
                    b["hours_close"][r["h_close"]][0] += r["rev"]
                    if not is_storned:
                        b["hours_close"][r["h_close"]][1] += r["checks"]
                if r["h_open"] in b["hours_open"]:
                    b["hours_open"][r["h_open"]][0] += r["rev"]
                    if not is_storned:
                        b["hours_open"][r["h_open"]][1] += r["checks"]
            else:
                if not is_storned:
                    b["open_rev"] += r["rev"]
                    b["open_checks"] += r["checks"]
                    d_slot["open_rev"] += r["rev"]
                    d_slot["open_checks"] += r["checks"]
                    ch_slot = b["channels"][r["channel"]]
                    ch_slot[2] += r["rev"]
                    ch_slot[3] += r["checks"]
                    if r["h_open"] in b["hours_open"]:
                        b["hours_open"][r["h_open"]][0] += r["rev"]
                        b["hours_open"][r["h_open"]][1] += r["checks"]

    out: dict = {}
    for key, b in buckets.items():
        # Filter departments that actually have closed or open activity
        dept_rows = []
        for dept_name, dv in b["depts"].items():
            if dv["rev"] == 0 and dv["open_rev"] == 0 and dv["checks"] == 0 and dv["open_checks"] == 0:
                continue
            dept_rows.append(
                [
                    dept_name,
                    dv["contour"],
                    _d2f(dv["rev"]),
                    int(dv["checks"]),
                    _d2f(dv["open_rev"]),
                    int(dv["open_checks"]),
                    _d2f(dv["disc"]),
                    _d2f(dv["channels"].get("Доставка", Decimal("0"))),
                    _d2f(dv["channels"].get("Самовывоз", Decimal("0"))),
                    _d2f(dv["channels"].get("Зал", Decimal("0"))),
                ]
            )
        dept_rows.sort(key=lambda x: (-x[2], -x[4], x[0]))

        ch_rows = []
        for ch_name in ("Доставка", "Самовывоз", "Зал"):
            v = b["channels"].get(ch_name)
            if v and (v[0] != 0 or v[1] != 0 or v[2] != 0 or v[3] != 0):
                ch_rows.append([ch_name, _d2f(v[0]), int(v[1]), _d2f(v[2]), int(v[3])])

        ot_rows = [[k, _d2f(v[0]), int(v[1])] for k, v in b["order_types"].items() if v[0] != 0 or v[1] != 0]
        ot_rows.sort(key=lambda x: -x[1])

        pg_rows = [[k, _d2f(v[0]), int(v[1])] for k, v in b["pay_groups"].items() if v[0] != 0 or v[1] != 0]
        pg_rows.sort(key=lambda x: -x[1])

        pc_rows = [[k, _d2f(v[0]), int(v[1])] for k, v in b["pay_combos"].items() if v[0] != 0 or v[1] != 0]
        pc_rows.sort(key=lambda x: -x[1])

        out[key] = {
            "rev": _d2f(b["rev"]),
            "gross": _d2f(b["gross"]),
            "disc": _d2f(b["disc"]),
            "checks": int(b["checks"]),
            "open_rev": _d2f(b["open_rev"]),
            "open_checks": int(b["open_checks"]),
            "points_closed": sum(1 for d in dept_rows if d[2] > 0),
            "points_active": len(dept_rows),
            "hc": [[h, _d2f(b["hours_close"][h][0]), int(b["hours_close"][h][1])] for h in OP_HOUR_ORDER],
            "ho": [[h, _d2f(b["hours_open"][h][0]), int(b["hours_open"][h][1])] for h in OP_HOUR_ORDER],
            "ch": ch_rows,
            "ot": ot_rows,
            "pg": pg_rows,
            "pc": pc_rows,
            "depts": dept_rows,
        }
    return out


def build_benchmark_map(day_agg: dict) -> dict:
    """Compact benchmark object keyed by contour for fast JS comparison."""
    out = {}
    for key in ("total", "fuji", "sakura"):
        b = day_agg[key]
        out[key] = {
            "rev": b["rev"],
            "checks": b["checks"],
            "hc": b["hc"],
            "ho": b["ho"],
            "depts": {d[0]: [d[2], d[3]] for d in b["depts"]},
        }
    return out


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
    m = re.search(r"const\s+ENC_PAYLOAD\s*=\s*(\{.*?\});", html)
    if not m:
        raise RuntimeError("Self-check FAIL: ENC_PAYLOAD not found in generated HTML")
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
        if len(name) >= 5 and name != "(без точки)" and name in outside:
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


def render_placeholder_html() -> str:
    return """<!doctype html>
<html lang="ru">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<meta name="robots" content="noindex, nofollow">
<title>Фуджи — пульс выручки сегодня (защищённый отчёт)</title>
<style>
  *{box-sizing:border-box}
  html{background:#edf2f3;color:#192d37;font:14px/1.45 'Segoe UI',-apple-system,BlinkMacSystemFont,Arial,sans-serif}
  body{margin:0;min-height:100vh;display:flex;align-items:center;justify-content:center;padding:18px}
  .card{width:100%;max-width:440px;background:#fff;border-top:5px solid #245d56;box-shadow:0 4px 18px rgba(19,62,57,.1);padding:26px 28px}
  .kicker{font-size:11px;font-weight:700;letter-spacing:.06em;text-transform:uppercase;color:#245d56;margin-bottom:6px}
  h1{margin:0 0 8px;font-size:20px;line-height:1.2;color:#133e39}
  p{margin:0 0 12px;color:#4b626c;font-size:13px}
</style>
</head>
<body>
  <div class="card">
    <div class="kicker">Фуджи · Оперативный пульс</div>
    <h1>Ожидается первая защищённая выгрузка</h1>
    <p>После первого запуска GitHub Actions здесь появится защищённая паролем онлайн-сводка текущего дня из iikoChain.</p>
  </div>
</body>
</html>
"""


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
    --month-bg: #edf5f3;
    --total-bg: #eef4f3;
    --ytd-bg: #dceae7;
    --empty-bg: #f8fbfb;
    --border: #d5e1df;
    --border-strong: #84a59e;
    --muted: #4b626c;
    --accent-soft: #eef6f4;
    --pos: #1e6b52;
    --pos-bg: #e7f4ef;
    --neg: #9e2a2b;
    --neg-bg: #fbeceb;
    --warn: #8a5314;
    --warn-bg: #fdf4e4;
  }}
  * {{ box-sizing: border-box; }}
  html {{
    background: var(--bg);
    color: var(--ink);
    font: 13px/1.35 'Segoe UI', -apple-system, BlinkMacSystemFont, Arial, sans-serif;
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
  .auth-title {{
    font-size: 20px;
    font-weight: 700;
    color: var(--dark);
    margin: 0 0 6px;
    line-height: 1.2;
  }}
  .auth-sub {{
    font-size: 12.2px;
    color: var(--muted);
    margin: 0 0 16px;
    line-height: 1.4;
  }}
  .auth-label {{
    display: block;
    font-size: 11.5px;
    font-weight: 600;
    color: var(--head-ink);
    margin-bottom: 5px;
  }}
  .auth-input {{
    width: 100%;
    padding: 9px 11px;
    border: 1px solid var(--border-strong);
    border-radius: 5px;
    font: 14px/1.3 'Segoe UI', Arial, sans-serif;
    color: var(--ink);
    background: #fbfdfd;
  }}
  .auth-input:focus {{
    outline: none;
    border-color: var(--primary);
    box-shadow: 0 0 0 3px rgba(36, 93, 86, 0.14);
  }}
  .auth-row {{
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 8px;
    margin: 11px 0 14px;
    font-size: 12px;
    color: var(--muted);
  }}
  .auth-row label {{
    display: inline-flex;
    align-items: center;
    gap: 6px;
    cursor: pointer;
    user-select: none;
  }}
  .auth-btn {{
    width: 100%;
    border: 0;
    border-radius: 5px;
    background: var(--primary);
    color: #fff;
    font: 700 13px/1.2 'Segoe UI', Arial, sans-serif;
    padding: 10px 14px;
    cursor: pointer;
  }}
  .auth-btn:hover {{ background: var(--dark); }}
  .auth-btn:disabled {{ opacity: 0.65; cursor: wait; }}
  .auth-err {{
    display: none;
    margin-top: 11px;
    padding: 8px 10px;
    border-radius: 4px;
    background: #fdf0f0;
    border: 1px solid #ecc7c7;
    color: #8b2020;
    font-size: 12px;
  }}
  .auth-err.visible {{ display: block; }}
  .auth-foot {{
    margin-top: 14px;
    padding-top: 10px;
    border-top: 1px solid var(--border);
    font-size: 10.8px;
    color: var(--muted);
    line-height: 1.35;
  }}
  main#app {{
    display: none;
    max-width: 1380px;
    margin: 0 auto;
    background: var(--surface);
    border-top: 5px solid var(--primary);
    box-shadow: 0 2px 12px rgba(19, 62, 57, 0.08);
    padding: 14px 20px 14px;
  }}
  main#app.visible {{ display: block; }}
  .top-row {{
    display: flex;
    align-items: flex-start;
    justify-content: space-between;
    gap: 12px;
    flex-wrap: wrap;
    border-bottom: 1px solid var(--border);
    padding-bottom: 9px;
  }}
  .kicker {{
    display: flex;
    align-items: center;
    gap: 8px;
    font-size: 11px;
    font-weight: 700;
    letter-spacing: 0.06em;
    text-transform: uppercase;
    color: var(--primary);
    margin-bottom: 2px;
  }}
  .live-dot {{
    display: inline-block;
    width: 8px;
    height: 8px;
    border-radius: 50%;
    background: #2b9c75;
    box-shadow: 0 0 0 3px rgba(43, 156, 117, 0.22);
  }}
  .live-dot.idle {{
    background: #9aaeb3;
    box-shadow: none;
  }}
  h1 {{
    font-size: 20px;
    line-height: 1.15;
    color: var(--dark);
    margin: 0 0 3px;
    font-weight: 700;
  }}
  .sub {{
    font-size: 11.6px;
    color: var(--muted);
    margin: 0;
  }}
  .controls {{
    display: flex;
    flex-wrap: wrap;
    gap: 7px;
    align-items: center;
    justify-content: flex-end;
  }}
  .seg-wrap {{
    display: flex;
    align-items: center;
    gap: 3px;
    background: var(--accent-soft);
    border: 1px solid var(--border);
    border-radius: 6px;
    padding: 2px;
  }}
  .seg-btn {{
    border: 0;
    background: transparent;
    color: var(--head-ink);
    font: 600 11px/1.15 'Segoe UI', Arial, sans-serif;
    padding: 5px 8px;
    border-radius: 4px;
    cursor: pointer;
    white-space: nowrap;
  }}
  .seg-btn:hover {{ background: rgba(36, 93, 86, 0.09); }}
  .seg-btn.active {{
    background: var(--primary);
    color: #fff;
  }}
  .nav-btn {{
    display: inline-flex;
    align-items: center;
    gap: 4px;
    border: 1px solid var(--border-strong);
    background: #fff;
    color: var(--head-ink);
    font: 600 11px/1.15 'Segoe UI', Arial, sans-serif;
    padding: 6px 9px;
    border-radius: 6px;
    cursor: pointer;
    white-space: nowrap;
    text-decoration: none;
  }}
  .nav-btn:hover {{
    background: #f2f7f6;
    border-color: var(--primary);
    color: var(--dark);
  }}
  .kpi-strip {{
    display: grid;
    grid-template-columns: repeat(5, minmax(0, 1fr));
    gap: 8px;
    margin: 12px 0 12px;
  }}
  .kpi {{
    border: 1px solid var(--border);
    border-left: 3.5px solid var(--primary);
    background: #fbfdfd;
    padding: 8px 10px;
  }}
  .kpi.dark {{ border-left-color: var(--dark); background: #f2f8f6; }}
  .kpi.warn {{ border-left-color: #d4933b; background: #fffbf4; }}
  .kpi-lbl {{
    font-size: 10.2px;
    color: var(--muted);
    text-transform: uppercase;
    letter-spacing: 0.03em;
    font-weight: 700;
    margin-bottom: 2px;
  }}
  .kpi-val {{
    font-size: 18px;
    font-weight: 700;
    color: var(--dark);
    font-variant-numeric: tabular-nums;
    line-height: 1.15;
  }}
  .kpi-val.small {{ font-size: 14.5px; }}
  .kpi-sub {{
    font-size: 10.6px;
    color: var(--muted);
    margin-top: 3px;
    font-variant-numeric: tabular-nums;
    line-height: 1.25;
  }}
  .badge {{
    display: inline-block;
    font-size: 10px;
    font-weight: 700;
    padding: 1px 5px;
    border-radius: 3px;
    font-variant-numeric: tabular-nums;
    white-space: nowrap;
  }}
  .badge.pos {{ color: var(--pos); background: var(--pos-bg); }}
  .badge.neg {{ color: var(--neg); background: var(--neg-bg); }}
  .badge.neu {{ color: var(--muted); background: #edf2f3; }}
  .notice {{
    display: none;
    margin: 0 0 10px;
    padding: 8px 11px;
    border-radius: 4px;
    background: var(--warn-bg);
    border: 1px solid #ead2a6;
    color: var(--warn);
    font-size: 12px;
  }}
  .notice.visible {{ display: block; }}
  .card {{
    border: 1px solid var(--border);
    background: #fff;
    margin-bottom: 11px;
  }}
  .card-head {{
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 10px;
    flex-wrap: wrap;
    background: #f3f8f7;
    border-bottom: 1px solid var(--border);
    padding: 6px 10px;
    font-size: 12px;
    font-weight: 700;
    color: var(--dark);
  }}
  .card-meta {{
    font-size: 10.8px;
    font-weight: 600;
    color: var(--muted);
    font-variant-numeric: tabular-nums;
  }}
  .two-col {{
    display: grid;
    grid-template-columns: repeat(2, minmax(0, 1fr));
    gap: 11px;
    margin-bottom: 11px;
  }}
  .two-col .card {{ margin-bottom: 0; }}
  .tbl-wrap {{
    overflow-x: auto;
    -webkit-overflow-scrolling: touch;
  }}
  table {{
    width: 100%;
    border-collapse: collapse;
    font-variant-numeric: tabular-nums;
    font-size: 11.4px;
    line-height: 1.28;
  }}
  th, td {{
    padding: 5px 8px;
    border-bottom: 1px solid var(--border);
    border-right: 1px solid #e7efed;
    text-align: right;
    white-space: nowrap;
  }}
  th:last-child, td:last-child {{ border-right: 0; }}
  thead th {{
    background: var(--head-bg);
    color: var(--head-ink);
    font-size: 10.3px;
    font-weight: 700;
    text-align: right;
    border-bottom: 1.5px solid var(--primary);
  }}
  th.left, td.left {{ text-align: left; }}
  th.center, td.center {{ text-align: center; }}
  tbody tr:hover td {{ background: #f6faf9; }}
  tbody tr.cur-hour td {{ background: #eef6f4; font-weight: 600; }}
  tbody tr.total-row td {{
    background: var(--ytd-bg);
    font-weight: 700;
    color: var(--dark);
    border-top: 1.5px solid var(--primary);
    border-bottom: 0;
  }}
  tbody tr:last-child td {{ border-bottom: 0; }}
  .bar-cell {{
    min-width: 130px;
    width: 24%;
    text-align: left;
  }}
  .bar-track {{
    position: relative;
    width: 100%;
    height: 11px;
    background: #eaf1ef;
    border-radius: 2px;
    overflow: hidden;
  }}
  .bar-fill {{
    height: 100%;
    background: linear-gradient(90deg, #5eb09c 0%, #245d56 100%);
    border-radius: 2px;
  }}
  .bar-fill.bench {{
    position: absolute;
    left: 0;
    top: 0;
    height: 100%;
    background: transparent;
    border-right: 2px solid #d4933b;
    border-radius: 0;
  }}
  .bar-fill.ch-del {{ background: #245d56; }}
  .bar-fill.ch-pic {{ background: #5a9c8f; }}
  .bar-fill.ch-zal {{ background: #d4933b; }}
  .contour-pill {{
    display: inline-block;
    font-size: 9.2px;
    font-weight: 700;
    padding: 0 4px;
    border-radius: 3px;
    margin-left: 5px;
    vertical-align: middle;
  }}
  .contour-pill.fuji {{ color: #214a43; background: #e3f0ed; }}
  .contour-pill.sakura {{ color: #7a4b12; background: #faefd9; }}
  .empty-state {{
    padding: 18px 14px;
    text-align: center;
    color: var(--muted);
    font-size: 12px;
  }}
  .sub-list {{
    padding: 6px 10px 8px;
    border-top: 1px dashed var(--border);
    font-size: 10.6px;
    color: var(--muted);
    display: flex;
    flex-wrap: wrap;
    gap: 6px 14px;
  }}
  .sub-list b {{ color: var(--dark); font-variant-numeric: tabular-nums; }}
  footer {{
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 10px;
    flex-wrap: wrap;
    border-top: 1px solid var(--border);
    margin-top: 6px;
    padding-top: 8px;
    font-size: 10.5px;
    color: var(--muted);
  }}
  code {{
    font-family: Consolas, 'Courier New', monospace;
    font-size: 0.94em;
    background: #f0f5f4;
    padding: 0 3px;
    border-radius: 3px;
  }}
  @media (max-width: 1050px) {{
    .kpi-strip {{ grid-template-columns: repeat(3, minmax(0, 1fr)); }}
    .two-col {{ grid-template-columns: 1fr; }}
  }}
  @media (max-width: 680px) {{
    body {{ padding: 6px; }}
    main#app {{ padding: 10px 10px 12px; }}
    h1 {{ font-size: 16.5px; }}
    .kpi-strip {{ grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 6px; }}
    .kpi-val {{ font-size: 15.5px; }}
    .controls {{ justify-content: flex-start; }}
    table {{ font-size: 10.6px; }}
    th, td {{ padding: 4px 5px; }}
    .bar-cell {{ min-width: 72px; }}
  }}
</style>
</head>
<body>

<section id="auth-gate" aria-label="Вход в отчёт">
  <form class="auth-card" id="auth-form" autocomplete="off">
    <div class="auth-kicker">Фуджи · Закрытый отчёт</div>
    <h2 class="auth-title">Пульс выручки сегодня</h2>
    <p class="auth-sub">Оперативные данные из iikoChain обновляются каждые 30 минут в рабочее время (10:00–01:30 Самара). Пароль общий с матрицей по дням.</p>
    <label class="auth-label" for="pw-input">Пароль доступа</label>
    <input class="auth-input" id="pw-input" type="password" placeholder="Введите пароль" autocomplete="current-password" required>
    <div class="auth-row">
      <label><input type="checkbox" id="pw-remember" checked> Запомнить на этом устройстве</label>
    </div>
    <button class="auth-btn" id="auth-submit" type="submit">Открыть отчёт</button>
    <div class="auth-err" id="auth-err" role="alert"></div>
    <div class="auth-foot">Данные зашифрованы алгоритмом AES-256-GCM и расшифровываются только локально в вашем браузере.</div>
  </form>
</section>

<main id="app">
  <header class="top-row">
    <div>
      <div class="kicker">
        <span class="live-dot" id="live-dot"></span>
        <span id="kicker-text">Фуджи · Оперативный пульс дня</span>
      </div>
      <h1 id="main-title">Выручка сегодня в реальном времени</h1>
      <p class="sub" id="subtitle"></p>
    </div>
    <div class="controls" aria-label="Параметры отображения">
      <div class="seg-wrap" role="group" aria-label="День">
        <button type="button" class="seg-btn active" data-day="today" id="btn-today">Сегодня</button>
        <button type="button" class="seg-btn" data-day="yesterday" id="btn-yesterday">Вчера</button>
      </div>
      <div class="seg-wrap" role="group" aria-label="Контур">
        <button type="button" class="seg-btn active" data-contour="total">Вся сеть</button>
        <button type="button" class="seg-btn" data-contour="fuji">Только Фуджи</button>
        <button type="button" class="seg-btn" data-contour="sakura">Сакура</button>
      </div>
      <div class="seg-wrap" role="group" aria-label="Единицы">
        <button type="button" class="seg-btn active" data-unit="ths">тыс. ₽</button>
        <button type="button" class="seg-btn" data-unit="mln">млн ₽</button>
      </div>
      <a class="nav-btn" href="revenue-matrix-2026.html">← Матрица по дням</a>
      <button type="button" class="nav-btn" id="logout-btn" title="Очистить сохранённый пароль">Выйти</button>
    </div>
  </header>

  <div class="notice" id="notice-bar"></div>
  <section class="kpi-strip" id="kpi-strip" aria-label="Ключевые показатели"></section>

  <section class="card">
    <div class="card-head">
      <span id="hourly-title">Почасовая динамика дня</span>
      <div style="display:flex;align-items:center;gap:10px;flex-wrap:wrap">
        <div class="seg-wrap" role="group" aria-label="Шкала времени">
          <button type="button" class="seg-btn active" data-hmode="close">По закрытию (касса)</button>
          <button type="button" class="seg-btn" data-hmode="open">По открытию (спрос)</button>
        </div>
        <span class="card-meta" id="hourly-meta"></span>
      </div>
    </div>
    <div class="tbl-wrap" id="hourly-root"></div>
  </section>

  <div class="two-col">
    <section class="card">
      <div class="card-head">
        <span>Каналы продаж</span>
        <span class="card-meta" id="channels-meta"></span>
      </div>
      <div class="tbl-wrap" id="channels-root"></div>
      <div class="sub-list" id="ordertypes-root"></div>
    </section>

    <section class="card">
      <div class="card-head">
        <span>Типы оплат</span>
        <span class="card-meta" id="payments-meta"></span>
      </div>
      <div class="tbl-wrap" id="payments-root"></div>
      <div class="sub-list" id="paycombos-root"></div>
    </section>
  </div>

  <section class="card">
    <div class="card-head">
      <span id="depts-title">Рейтинг точек</span>
      <span class="card-meta" id="depts-meta"></span>
    </div>
    <div class="tbl-wrap" id="depts-root"></div>
  </section>

  <footer>
    <div id="footer-left"></div>
    <div id="footer-right">Критерий факта: закрытые заказы (<code>CloseTime</code> заполнен, <code>NOT_DELETED</code>). Открытые заказы показаны справочно отдельно.</div>
  </footer>
</main>

<script>
(function() {{
  const ENC_PAYLOAD = {enc_json};
  const STORAGE_KEY = 'fuji_matrix_auth_v1';

  const authGate = document.getElementById('auth-gate');
  const authForm = document.getElementById('auth-form');
  const pwInput = document.getElementById('pw-input');
  const pwRemember = document.getElementById('pw-remember');
  const authSubmit = document.getElementById('auth-submit');
  const authErr = document.getElementById('auth-err');
  const appEl = document.getElementById('app');

  function showErr(msg) {{
    authErr.textContent = msg;
    authErr.classList.add('visible');
  }}
  function clearErr() {{
    authErr.textContent = '';
    authErr.classList.remove('visible');
  }}
  function b64ToBytes(b64) {{
    const bin = atob(b64);
    const out = new Uint8Array(bin.length);
    for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
    return out;
  }}
  async function decryptPayload(password) {{
    if (!window.crypto || !window.crypto.subtle) throw new Error('NO_WEBCRYPTO');
    const enc = new TextEncoder();
    const baseKey = await window.crypto.subtle.importKey('raw', enc.encode(password), 'PBKDF2', false, ['deriveKey']);
    const aesKey = await window.crypto.subtle.deriveKey(
      {{ name: 'PBKDF2', salt: b64ToBytes(ENC_PAYLOAD.salt), iterations: ENC_PAYLOAD.iter, hash: 'SHA-256' }},
      baseKey,
      {{ name: 'AES-GCM', length: 256 }},
      false,
      ['decrypt']
    );
    const plainBuf = await window.crypto.subtle.decrypt(
      {{ name: 'AES-GCM', iv: b64ToBytes(ENC_PAYLOAD.iv) }},
      aesKey,
      b64ToBytes(ENC_PAYLOAD.ct)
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

  function initDashboard(payload) {{
    const META = payload.meta;
    const DAYS = payload.days;
    const BENCH = payload.bench;
    const CONTOUR_NAMES = {{
      total: 'Вся сеть (Фуджи + Сакура)',
      fuji: 'Только Фуджи',
      sakura: 'Только Сакура',
    }};
    const OP_ORDER = [];
    for (let h = 9; h < 24; h++) OP_ORDER.push(String(h).padStart(2, '0'));
    for (let h = 0; h < 9; h++) OP_ORDER.push(String(h).padStart(2, '0'));

    const state = {{
      dayKey: 'today',
      contour: 'total',
      unit: 'ths',
      hmode: 'close',
    }};

    // If today has no activity yet (e.g. early morning before 10:00), keep Today selectable
    // and show a clear notice pointing to Yesterday
    const btnToday = document.getElementById('btn-today');
    const btnYest = document.getElementById('btn-yesterday');
    btnToday.textContent = 'Сегодня ' + fmtDateRu(META.today).slice(0, 5);
    btnYest.textContent = 'Вчера ' + fmtDateRu(META.yesterday).slice(0, 5);

    function fmtVal(v, kind) {{
      if (state.unit === 'mln') {{
        const dec = kind === 'kpi' ? 2 : 3;
        return (v / 1e6).toLocaleString('ru-RU', {{ minimumFractionDigits: dec, maximumFractionDigits: dec }});
      }}
      return Math.round(v / 1000).toLocaleString('ru-RU').replace(/\\u00a0/g, ' ');
    }}
    function unitTag() {{
      return state.unit === 'mln' ? 'млн ₽' : 'тыс. ₽';
    }}
    function pctBadge(cur, ref) {{
      if (!ref || ref <= 0) return '<span class="badge neu">—</span>';
      const pct = ((cur - ref) / ref) * 100;
      const sign = pct >= 0 ? '+' : '';
      const cls = pct >= 0.5 ? 'pos' : (pct <= -0.5 ? 'neg' : 'neu');
      return '<span class="badge ' + cls + '">' + sign + pct.toLocaleString('ru-RU', {{ minimumFractionDigits: 1, maximumFractionDigits: 1 }}) + '%</span>';
    }}

    function benchToTime(benchArr, dayKey) {{
      if (dayKey === 'yesterday') {{
        return benchArr.reduce((s, r) => s + r[1], 0);
      }}
      const curHour = META.now_hour_str;
      const curIdx = OP_ORDER.indexOf(curHour);
      const frac = Math.max(0, Math.min(1, META.now_minute / 60));
      let sum = 0;
      for (let i = 0; i < benchArr.length; i++) {{
        const h = benchArr[i][0];
        const v = benchArr[i][1];
        const idx = OP_ORDER.indexOf(h);
        if (idx < curIdx) sum += v;
        else if (idx === curIdx) sum += v * frac;
      }}
      return sum;
    }}

    function renderAll() {{
      const dayIso = state.dayKey === 'today' ? META.today : META.yesterday;
      const benchIso = state.dayKey === 'today' ? META.today_bench : META.yesterday_bench;
      const d = DAYS[state.dayKey][state.contour];
      const bn = BENCH[state.dayKey][state.contour];
      const u = unitTag();
      const isToday = state.dayKey === 'today';

      const liveDot = document.getElementById('live-dot');
      liveDot.classList.toggle('idle', !(isToday && (d.rev > 0 || d.open_rev > 0)));
      document.getElementById('kicker-text').textContent =
        (isToday ? 'Фуджи · Оперативный пульс дня' : 'Фуджи · Снимок вчерашнего дня') + ' · ' + weekdayName(dayIso);
      document.getElementById('main-title').textContent =
        'Выручка за ' + fmtDateRu(dayIso) + ' (' + weekdayName(dayIso) + ')';
      document.getElementById('subtitle').textContent =
        CONTOUR_NAMES[state.contour] + ' · обновлено ' + META.updated_samara + ' Самара · ' +
        'точек с выручкой: ' + d.points_closed + ' (активных: ' + d.points_active + ') · источник: iikoChain API';

      const noticeBar = document.getElementById('notice-bar');
      const notices = [];
      if (META.warnings && META.warnings.length) notices.push(META.warnings.join(' · '));
      if (isToday && d.rev === 0 && d.open_rev === 0) {{
        notices.push('За сегодня (' + fmtDateRu(dayIso) + ') в iikoChain пока нет закрытых или открытых заказов. Посмотрите вкладку «Вчера».');
      }}
      if (notices.length) {{
        noticeBar.textContent = notices.join(' ');
        noticeBar.classList.add('visible');
      }} else {{
        noticeBar.classList.remove('visible');
      }}

      // Benchmark comparison (to current hour for today, full day for yesterday)
      const hField = state.hmode === 'open' ? 'ho' : 'hc';
      const benchRef = benchToTime(bn.hc, state.dayKey);
      const benchLabel = isToday
        ? ('аналог ' + weekdayName(benchIso) + ' ' + fmtDateRu(benchIso).slice(0, 5) + ' к ' + META.updated_samara.slice(11, 16))
        : ('аналог ' + weekdayName(benchIso) + ' ' + fmtDateRu(benchIso).slice(0, 5) + ' (весь день)');
      const avgCheck = d.checks > 0 ? d.rev / d.checks : 0;
      const benchFullDay = bn.rev;
      const progressPct = benchFullDay > 0 ? (d.rev / benchFullDay * 100) : 0;

      // Channels summary for KPI card
      const chMap = {{}};
      for (const row of d.ch) chMap[row[0]] = row;
      const delPct = d.rev > 0 ? Math.round(((chMap['Доставка'] ? chMap['Доставка'][1] : 0) / d.rev) * 100) : 0;
      const picPct = d.rev > 0 ? Math.round(((chMap['Самовывоз'] ? chMap['Самовывоз'][1] : 0) / d.rev) * 100) : 0;
      const zalPct = d.rev > 0 ? Math.max(0, 100 - delPct - picPct) : 0;

      // Payments summary for KPI card
      let noncashRev = 0, cashRev = 0, mixRev = 0;
      for (const row of d.pg) {{
        if (row[0] === 'Безналичные') noncashRev += row[1];
        else if (row[0] === 'Наличные') cashRev += row[1];
        else if (row[0] === 'Смешанная') mixRev += row[1];
      }}
      const noncashPct = d.rev > 0 ? Math.round(((noncashRev + mixRev * 0.5) / d.rev) * 100) : 0;
      const discPct = d.gross > 0 ? (d.disc / d.gross * 100).toLocaleString('ru-RU', {{ minimumFractionDigits: 1, maximumFractionDigits: 1 }}) : '0,0';

      const kpis = [
        {{
          cls: 'dark',
          lbl: 'Выручка (закрытые чеки)',
          val: fmtVal(d.rev, 'kpi') + ' ' + u,
          sub: fmtInt(d.checks) + ' чек. · ср. чек ' + fmtRub(avgCheck),
        }},
        {{
          cls: '',
          lbl: isToday ? 'К этому же часу' : 'К дню-аналогу',
          val: (benchRef > 0 ? (((d.rev - benchRef) / benchRef * 100 >= 0 ? '+' : '') + ((d.rev - benchRef) / benchRef * 100).toLocaleString('ru-RU', {{ minimumFractionDigits: 1, maximumFractionDigits: 1 }}) + '%') : '—'),
          sub: benchLabel + ': ' + fmtVal(benchRef, 'kpi') + ' ' + u + ' · от всего дня: ' + progressPct.toLocaleString('ru-RU', {{ minimumFractionDigits: 0, maximumFractionDigits: 0 }}) + '%',
        }},
        {{
          cls: d.open_rev > 0 ? 'warn' : '',
          lbl: 'В работе (открытые)',
          val: fmtVal(d.open_rev, 'kpi') + ' ' + u,
          sub: d.open_checks > 0 ? (fmtInt(d.open_checks) + ' открытых заказов') : 'все переданные заказы закрыты',
        }},
        {{
          cls: '',
          lbl: 'Каналы (Д / С / З)',
          val: delPct + '% / ' + picPct + '% / ' + zalPct + '%',
          sub: 'Дост. ' + fmtVal(chMap['Доставка'] ? chMap['Доставка'][1] : 0) + ' · Самовыв. ' + fmtVal(chMap['Самовывоз'] ? chMap['Самовывоз'][1] : 0) + ' · Зал ' + fmtVal(chMap['Зал'] ? chMap['Зал'][1] : 0),
          small: true,
        }},
        {{
          cls: '',
          lbl: 'Безнал / Скидки',
          val: d.pg.length ? (noncashPct + '% / ' + discPct + '%') : ('— / ' + discPct + '%'),
          sub: d.pg.length ? ('Нал: ' + fmtVal(cashRev) + ' ' + u + ' · скидки: ' + fmtVal(d.disc) + ' ' + u) : ('Скидки дня: ' + fmtVal(d.disc) + ' ' + u),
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

      // Hourly table
      const curArr = d[hField];
      const bnArr = bn[hField];
      const curHourIdx = OP_ORDER.indexOf(META.now_hour_str);
      let firstIdx = -1, lastIdx = -1;
      for (let i = 0; i < curArr.length; i++) {{
        const hasAny = curArr[i][1] > 0 || curArr[i][2] > 0 || (isToday && i <= curHourIdx && bnArr[i][1] > 0) || (!isToday && bnArr[i][1] > 0);
        if (hasAny) {{
          if (firstIdx === -1) firstIdx = i;
          lastIdx = i;
        }}
      }}
      if (firstIdx === -1) {{
        document.getElementById('hourly-root').innerHTML = '<div class="empty-state">За этот день почасовых данных пока нет.</div>';
        document.getElementById('hourly-meta').textContent = '';
      }} else {{
        const slice = [];
        let cumCur = 0, cumBn = 0, cumChk = 0, maxH = 0;
        for (let i = firstIdx; i <= lastIdx; i++) {{
          const h = curArr[i][0];
          const v = curArr[i][1];
          const chk = curArr[i][2];
          const bv = bnArr[i][1];
          if (v > maxH) maxH = v;
          if (bv > maxH) maxH = bv;
          cumCur += v;
          cumBn += bv;
          cumChk += chk;
          slice.push({{ i, h, v, chk, bv, cumCur, cumBn }});
        }}
        const hTitle = state.hmode === 'open'
          ? 'Почасовая динамика · По часу открытия заказа (спрос)'
          : 'Почасовая динамика · По часу закрытия (касса)';
        document.getElementById('hourly-title').textContent = hTitle;
        document.getElementById('hourly-meta').textContent = 'оранжевая метка — аналог ' + weekdayName(benchIso) + ' ' + fmtDateRu(benchIso).slice(0, 5) + ' · ' + u;

        let tbody = '';
        for (const r of slice) {{
          const isCur = isToday && r.i === curHourIdx;
          const pct = maxH > 0 ? Math.max(0, Math.round(r.v / maxH * 100)) : 0;
          const bpct = maxH > 0 ? Math.max(0, Math.round(r.bv / maxH * 100)) : 0;
          const avg = r.chk > 0 ? fmtRub(r.v / r.chk) : '—';
          const hLbl = r.h + ':00–' + r.h + ':59' + (isCur ? ' •' : '');
          tbody += '<tr class="' + (isCur ? 'cur-hour' : '') + '">' +
            '<td class="center">' + hLbl + '</td>' +
            '<td class="bar-cell"><div class="bar-track" title="Факт: ' + esc(fmtRub(r.v)) + ' · Аналог: ' + esc(fmtRub(r.bv)) + '">' +
              '<div class="bar-fill" style="width:' + pct + '%"></div>' +
              (r.bv > 0 ? '<div class="bar-fill bench" style="width:' + bpct + '%"></div>' : '') +
            '</div></td>' +
            '<td title="' + esc(fmtRub(r.v)) + '">' + (r.v > 0 ? fmtVal(r.v) : '—') + '</td>' +
            '<td style="color:#6c828a">' + (r.bv > 0 ? fmtVal(r.bv) : '—') + '</td>' +
            '<td title="' + esc(fmtRub(r.cumCur)) + '"><b>' + fmtVal(r.cumCur) + '</b></td>' +
            '<td style="color:#6c828a">' + fmtVal(r.cumBn) + '</td>' +
            '<td>' + ((r.cumCur > 0 && r.cumBn > 0 && (!isToday || r.i <= curHourIdx)) ? pctBadge(r.cumCur, r.cumBn) : '<span class="badge neu">—</span>') + '</td>' +
            '<td>' + (r.chk > 0 ? fmtInt(r.chk) : '—') + '</td>' +
            '<td>' + avg + '</td>' +
          '</tr>';
        }}
        tbody += '<tr class="total-row">' +
          '<td class="center">Итого</td><td></td>' +
          '<td>' + fmtVal(cumCur) + '</td>' +
          '<td>' + fmtVal(cumBn) + '</td>' +
          '<td>' + fmtVal(cumCur) + '</td>' +
          '<td>' + fmtVal(cumBn) + '</td>' +
          '<td>' + pctBadge(cumCur, isToday ? benchRef : cumBn) + '</td>' +
          '<td>' + fmtInt(cumChk) + '</td>' +
          '<td>' + (cumChk > 0 ? fmtRub(cumCur / cumChk) : '—') + '</td>' +
        '</tr>';
        document.getElementById('hourly-root').innerHTML =
          '<table><thead><tr>' +
            '<th class="center">Час</th><th class="left">Факт vs аналог</th>' +
            '<th>За час (' + u + ')</th><th>Аналог</th>' +
            '<th>Накоп. (' + u + ')</th><th>Накоп. аналог</th>' +
            '<th>Δ накоп.</th><th>Чеков</th><th>Ср. чек</th>' +
          '</tr></thead><tbody>' + tbody + '</tbody></table>';
      }}

      // Channels table
      document.getElementById('channels-meta').textContent = u;
      if (!d.ch.length) {{
        document.getElementById('channels-root').innerHTML = '<div class="empty-state">Нет данных по каналам.</div>';
        document.getElementById('ordertypes-root').innerHTML = '';
      }} else {{
        const chColors = {{ 'Доставка': 'ch-del', 'Самовывоз': 'ch-pic', 'Зал': 'ch-zal' }};
        const rowsHtml = d.ch.map(c => {{
          const share = d.rev > 0 ? (c[1] / d.rev * 100) : 0;
          const avg = c[2] > 0 ? fmtRub(c[1] / c[2]) : '—';
          return '<tr>' +
            '<td class="left"><b>' + esc(c[0]) + '</b></td>' +
            '<td class="bar-cell"><div class="bar-track"><div class="bar-fill ' + (chColors[c[0]] || '') + '" style="width:' + Math.round(share) + '%"></div></div></td>' +
            '<td title="' + esc(fmtRub(c[1])) + '">' + fmtVal(c[1]) + '</td>' +
            '<td>' + share.toLocaleString('ru-RU', {{ minimumFractionDigits: 1, maximumFractionDigits: 1 }}) + '%</td>' +
            '<td>' + fmtInt(c[2]) + '</td>' +
            '<td>' + avg + '</td>' +
            '<td style="color:#8a5314">' + (c[3] > 0 ? fmtVal(c[3]) : '—') + '</td>' +
          '</tr>';
        }}).join('');
        document.getElementById('channels-root').innerHTML =
          '<table><thead><tr><th class="left">Канал</th><th class="left">Доля</th><th>Выручка</th><th>%</th><th>Чеков</th><th>Ср. чек</th><th>В работе</th></tr></thead><tbody>' + rowsHtml + '</tbody></table>';
        document.getElementById('ordertypes-root').innerHTML = d.ot.map(o =>
          '<span>' + esc(o[0]) + ': <b>' + fmtVal(o[1]) + ' ' + u + '</b> (' + fmtInt(o[2]) + ')</span>'
        ).join('');
      }}

      // Payments table
      document.getElementById('payments-meta').textContent = u;
      if (!d.pg.length) {{
        document.getElementById('payments-root').innerHTML = '<div class="empty-state">Контур не вернул разбивку по типам оплат.</div>';
        document.getElementById('paycombos-root').innerHTML = '';
      }} else {{
        const pgHtml = d.pg.map(p => {{
          const share = d.rev > 0 ? (p[1] / d.rev * 100) : 0;
          return '<tr>' +
            '<td class="left"><b>' + esc(p[0]) + '</b></td>' +
            '<td class="bar-cell"><div class="bar-track"><div class="bar-fill" style="width:' + Math.round(share) + '%"></div></div></td>' +
            '<td title="' + esc(fmtRub(p[1])) + '">' + fmtVal(p[1]) + '</td>' +
            '<td>' + share.toLocaleString('ru-RU', {{ minimumFractionDigits: 1, maximumFractionDigits: 1 }}) + '%</td>' +
            '<td>' + fmtInt(p[2]) + '</td>' +
          '</tr>';
        }}).join('');
        document.getElementById('payments-root').innerHTML =
          '<table><thead><tr><th class="left">Группа оплаты</th><th class="left">Доля</th><th>Выручка</th><th>%</th><th>Чеков</th></tr></thead><tbody>' + pgHtml + '</tbody></table>';
        document.getElementById('paycombos-root').innerHTML = d.pc.slice(0, 6).map(p =>
          '<span>' + esc(p[0]) + ': <b>' + fmtVal(p[1]) + ' ' + u + '</b></span>'
        ).join('');
      }}

      // Departments table
      document.getElementById('depts-title').textContent = 'Рейтинг точек (' + d.depts.length + ')';
      document.getElementById('depts-meta').textContent = isToday
        ? ('Δ% к полному дню-аналогу ' + fmtDateRu(benchIso).slice(0, 5) + ' (прогресс выполнения) · ' + u)
        : ('Δ% к дню-аналогу ' + fmtDateRu(benchIso).slice(0, 5) + ' · ' + u);
      if (!d.depts.length) {{
        document.getElementById('depts-root').innerHTML = '<div class="empty-state">Нет активных точек за выбранный день.</div>';
      }} else {{
        const maxD = Math.max(...d.depts.map(x => x[2]), 1);
        const dRows = d.depts.map((x, idx) => {{
          const [name, cnt, rev, chk, oRev, oChk, disc, cDel, cPic, cZal] = x;
          const bInfo = bn.depts[name];
          const bRev = bInfo ? bInfo[0] : 0;
          const pct = Math.max(0, Math.round(rev / maxD * 100));
          const avg = chk > 0 ? fmtRub(rev / chk) : '—';
          const pill = state.contour === 'total'
            ? '<span class="contour-pill ' + cnt + '">' + (cnt === 'sakura' ? 'Сакура' : 'Фуджи') + '</span>'
            : '';
          const vsCell = bRev > 0
            ? (isToday
              ? ('<span class="badge neu">' + Math.round(rev / bRev * 100) + '%</span>')
              : pctBadge(rev, bRev))
            : '<span class="badge neu">—</span>';
          return '<tr>' +
            '<td class="center" style="color:#6c828a">' + (idx + 1) + '</td>' +
            '<td class="left"><b>' + esc(name) + '</b>' + pill + '</td>' +
            '<td class="bar-cell"><div class="bar-track"><div class="bar-fill" style="width:' + pct + '%"></div></div></td>' +
            '<td title="' + esc(fmtRub(rev)) + '"><b>' + fmtVal(rev) + '</b></td>' +
            '<td>' + vsCell + '</td>' +
            '<td>' + fmtInt(chk) + '</td>' +
            '<td>' + avg + '</td>' +
            '<td>' + (cDel > 0 ? fmtVal(cDel) : '—') + '</td>' +
            '<td>' + (cPic > 0 ? fmtVal(cPic) : '—') + '</td>' +
            '<td>' + (cZal > 0 ? fmtVal(cZal) : '—') + '</td>' +
            '<td style="color:#8a5314">' + (oRev > 0 ? (fmtVal(oRev) + ' (' + oChk + ')') : '—') + '</td>' +
          '</tr>';
        }}).join('');
        document.getElementById('depts-root').innerHTML =
          '<table><thead><tr>' +
            '<th class="center">#</th><th class="left">Точка</th><th class="left">Масштаб</th>' +
            '<th>Выручка</th><th>' + (isToday ? 'К аналогу' : 'Δ%') + '</th>' +
            '<th>Чеков</th><th>Ср. чек</th>' +
            '<th>Дост.</th><th>Самовыв.</th><th>Зал</th><th>В работе (шт)</th>' +
          '</tr></thead><tbody>' + dRows + '</tbody></table>';
      }}

      document.getElementById('footer-left').innerHTML =
        '<span>Источник: <code>iikoChain API (Фуджи + Сакура)</code> · обновлено ' + esc(META.updated_samara) + ' Самара · AES-256-GCM</span>';
    }}

    document.querySelectorAll('.seg-btn[data-day], .seg-btn[data-contour], .seg-btn[data-unit], .seg-btn[data-hmode]').forEach(btn => {{
      btn.addEventListener('click', () => {{
        const key = btn.dataset.day ? 'dayKey' : (btn.dataset.contour ? 'contour' : (btn.dataset.unit ? 'unit' : 'hmode'));
        state[key] = btn.dataset.day || btn.dataset.contour || btn.dataset.unit || btn.dataset.hmode;
        btn.parentElement.querySelectorAll('.seg-btn').forEach(b => b.classList.remove('active'));
        btn.classList.add('active');
        renderAll();
      }});
    }});

    document.getElementById('logout-btn').addEventListener('click', () => {{
      try {{ localStorage.removeItem(STORAGE_KEY); }} catch (e) {{}}
      location.reload();
    }});

    renderAll();
  }}

  async function tryUnlock(password, save, isAuto) {{
    clearErr();
    authSubmit.disabled = true;
    authSubmit.textContent = 'Расшифровка…';
    try {{
      const payload = await decryptPayload(password);
      if (save) {{
        try {{ localStorage.setItem(STORAGE_KEY, password); }} catch (e) {{}}
      }} else {{
        try {{ localStorage.removeItem(STORAGE_KEY); }} catch (e) {{}}
      }}
      authGate.classList.add('hidden');
      appEl.classList.add('visible');
      initDashboard(payload);
    }} catch (err) {{
      if (isAuto) {{
        try {{ localStorage.removeItem(STORAGE_KEY); }} catch (e) {{}}
      }}
      if (err && err.message === 'NO_WEBCRYPTO') {{
        showErr('Браузер заблокировал Web Crypto API. Откройте страницу по HTTPS (через ссылку GitHub Pages).');
      }} else {{
        showErr(isAuto ? 'Сохранённый пароль больше не подходит. Введите актуальный пароль.' : 'Неверный пароль. Проверьте раскладку и попробуйте снова.');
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
    parser = argparse.ArgumentParser(description="Build encrypted Fuji intraday revenue pulse HTML.")
    parser.add_argument("--out", type=Path, help="Output HTML path (defaults to OUT_HTML env or revenue-today.html).")
    parser.add_argument("--placeholder", action="store_true", help="Write clean placeholder HTML.")
    parser.add_argument("--force", action="store_true", help="Bypass 10-minute throttle and unchanged digest guard.")
    args = parser.parse_args()

    out_path = args.out or Path(os.environ.get("OUT_HTML", "revenue-today.html"))
    out_path.parent.mkdir(parents=True, exist_ok=True)

    if args.placeholder:
        out_path.write_text(render_placeholder_html(), encoding="utf-8")
        print(f"Wrote placeholder HTML: {out_path}")
        return 0

    now_epoch = int(time.time())
    if not args.force:
        prev_epoch = read_meta_int(out_path, "updated-epoch")
        if prev_epoch is not None and (now_epoch - prev_epoch) < MIN_REFRESH_INTERVAL_SEC:
            age_s = now_epoch - prev_epoch
            print(f"SKIP: last pulse update was {age_s}s ago (< {MIN_REFRESH_INTERVAL_SEC}s throttle).")
            return 0

    report_password = require_env("REPORT_PASSWORD")
    if len(report_password) < 6:
        raise RuntimeError("REPORT_PASSWORD must be at least 6 characters long.")

    now_samara = dt.datetime.now(SAMARA_TZ)
    today = now_samara.date()
    yesterday = today - dt.timedelta(days=1)
    today_bench = choose_benchmark_date(today)
    yesterday_bench = choose_benchmark_date(yesterday)

    # Query ranges: [yesterday..today], plus benchmark dates grouped cleanly
    query_ranges = [(yesterday, today)]
    if (today_bench - yesterday_bench).days == 1:
        query_ranges.append((yesterday_bench, today_bench))
    else:
        query_ranges.append((yesterday_bench, yesterday_bench))
        query_ranges.append((today_bench, today_bench))

    print(
        f"Intraday pulse run: today={today.isoformat()} yesterday={yesterday.isoformat()} "
        f"bench_today={today_bench.isoformat()} bench_yesterday={yesterday_bench.isoformat()} "
        f"samara_time={now_samara.strftime('%H:%M')}"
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
            c_rows, tel = fetch_contour_sales_detailed(contour_name, cfg[0], cfg[1], cfg[2], query_ranges)
            all_rows.extend(c_rows)
            contours_ok.append(contour_name)
            print(
                f"OK {contour_name}: rows={tel['rows']} elapsed={tel['elapsed_s']}s "
                f"schema={tel['schema']} pay_types={tel['has_pay_types']}"
            )
        except Exception as exc:
            warnings.append(f"Ошибка опроса {contour_name}")
            print(f"WARN {contour_name}: {_redact(str(exc), ())}")

    if not contours_ok:
        raise RuntimeError("No iikoChain contours succeeded — aborting without overwriting existing report.")

    today_agg = aggregate_day(all_rows, today.isoformat())
    yesterday_agg = aggregate_day(all_rows, yesterday.isoformat())
    today_bench_agg = aggregate_day(all_rows, today_bench.isoformat())
    yesterday_bench_agg = aggregate_day(all_rows, yesterday_bench.isoformat())

    # Safe public telemetry (NO revenue sums, NO average checks, NO department names)
    t_tot = today_agg["total"]
    t_fj = today_agg["fuji"]
    t_sk = today_agg["sakura"]
    hours_closed = [h for h, v, _ in t_tot["hc"] if v > 0]
    hours_open = [h for h, v, _ in t_tot["ho"] if v > 0]
    print(
        f"TELEMETRY today={today.isoformat()}: "
        f"has_today_revenue={t_tot['rev'] > 0} "
        f"has_open_orders={t_tot['open_checks'] > 0} "
        f"fuji_points={t_fj['points_active']} sakura_points={t_sk['points_active']} "
        f"fuji_closed_points={t_fj['points_closed']} sakura_closed_points={t_sk['points_closed']} "
        f"hours_closed={hours_closed} hours_open={hours_open}"
    )
    y_tot = yesterday_agg["total"]
    print(
        f"TELEMETRY yesterday={yesterday.isoformat()}: "
        f"has_revenue={y_tot['rev'] > 0} "
        f"points_active={y_tot['points_active']}"
    )

    payload = {
        "meta": {
            "today": today.isoformat(),
            "yesterday": yesterday.isoformat(),
            "today_bench": today_bench.isoformat(),
            "yesterday_bench": yesterday_bench.isoformat(),
            "updated_samara": now_samara.strftime("%d.%m.%Y %H:%M"),
            "now_hour_str": now_samara.strftime("%H"),
            "now_minute": now_samara.minute,
            "contours_ok": contours_ok,
            "warnings": warnings,
        },
        "days": {
            "today": today_agg,
            "yesterday": yesterday_agg,
        },
        "bench": {
            "today": build_benchmark_map(today_bench_agg),
            "yesterday": build_benchmark_map(yesterday_bench_agg),
        },
    }

    canonical = json.dumps(payload, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    digest_basis = json.dumps(
        {
            "today": payload["meta"]["today"],
            "yesterday": payload["meta"]["yesterday"],
            "today_bench": payload["meta"]["today_bench"],
            "yesterday_bench": payload["meta"]["yesterday_bench"],
            "contours_ok": contours_ok,
            "days": payload["days"],
            "bench": payload["bench"],
        },
        ensure_ascii=False,
        separators=(",", ":"),
    ).encode("utf-8")
    digest = compute_digest(digest_basis, report_password)

    existing_digest = read_existing_digest(out_path)
    if not args.force and existing_digest == digest:
        print(f"UNCHANGED: pulse data digest matches existing {out_path}")
        return 0

    enc_obj = encrypt_payload(canonical, report_password)
    html = render_encrypted_html(enc_obj, digest, now_epoch)
    dept_names = list({r["dept"] for r in all_rows})
    verify_encryption_and_no_leak(html, report_password, dept_names)

    out_path.write_text(html, encoding="utf-8")
    print(f"WROTE encrypted pulse HTML: {out_path} ({out_path.stat().st_size:,} bytes, digest={digest[:12]}...)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
