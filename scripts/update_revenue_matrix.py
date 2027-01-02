#!/usr/bin/env python3
"""Fetch closed daily Fuji/Sakura revenue from PostgreSQL fuji_new (read-only),
run DQ checks, encrypt payload with AES-256-GCM, and emit a self-contained
password-protected one-page HTML report for GitHub Pages.
"""

from __future__ import annotations

import argparse
import base64
import csv
import datetime as dt
import hashlib
import hmac
import json
import os
import re
import sys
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

TEMPLATE_VERSION = "fuji-matrix-enc-v4"
PBKDF2_ITERATIONS = 600_000
SAMARA_TZ = ZoneInfo("Europe/Samara")

CONTROL_MONTHS = {
    "2026-01": Decimal("225062585.50"),
    "2026-10": Decimal("219826196.00"),
    "2026-11": Decimal("201107580.00"),
}
CONTROL_TOLERANCE = Decimal("50000.00")

SQL_QUERY = """
WITH raw AS MATERIALIZED (
    SELECT id,
           order_uuid,
           open_date_typed::date AS day,
           close_time,
           organization_uuid,
           coalesce(nullif(btrim(order_type), ''), '(нет)') AS order_type,
           coalesce(nullif(btrim(company), ''), '(нет)') AS company,
           coalesce(storned, '') = 'TRUE' AS is_storned,
           dish_discount_sum_int::numeric AS revenue
    FROM public.orders
    WHERE open_date_typed >= DATE '2026-01-01'
      AND open_date_typed < (now() AT TIME ZONE 'Europe/Samara')::date
), dedup AS MATERIALIZED (
    SELECT DISTINCT ON (order_uuid, revenue) *
    FROM raw
    ORDER BY order_uuid, revenue,
             (order_type = '(нет)') ASC,
             day, id
)
SELECT day,
       extract(year FROM day)::int AS cal_year,
       extract(month FROM day)::int AS month_num,
       extract(isoyear FROM day)::int AS iso_year,
       extract(week FROM day)::int AS iso_week,
       extract(isodow FROM day)::int AS iso_dow,
       round(sum(coalesce(revenue, 0)), 2) AS revenue_total,
       round(coalesce(sum(revenue) FILTER (WHERE company <> 'Sakura'), 0), 2) AS revenue_fuji,
       round(coalesce(sum(revenue) FILTER (WHERE company = 'Sakura'), 0), 2) AS revenue_sakura,
       count(DISTINCT order_uuid) FILTER (WHERE NOT is_storned) AS checks_total,
       count(DISTINCT CASE WHEN organization_uuid = 41 THEN 58 ELSE organization_uuid END) AS points_cnt,
       count(*) FILTER (WHERE NOT is_storned AND close_time IS NULL) AS open_checks
FROM dedup
GROUP BY 1
ORDER BY 1;
""".strip()


def require_env(name: str) -> str:
    val = os.environ.get(name, "").strip()
    if not val:
        raise RuntimeError(f"Missing required environment variable: {name}")
    return val


def fetch_from_pg() -> list[dict]:
    import psycopg

    host = require_env("FUJI_PG_HOST")
    port = int(require_env("FUJI_PG_PORT"))
    dbname = require_env("FUJI_PG_DB")
    user = require_env("FUJI_PG_USER")
    password = require_env("FUJI_PG_PASSWORD")
    sslmode = os.environ.get("FUJI_PG_SSLMODE", "prefer").strip() or "prefer"

    print(f"Connecting read-only to {host}:{port}/{dbname} as {user} (sslmode={sslmode})")
    conn = psycopg.connect(
        host=host,
        port=port,
        dbname=dbname,
        user=user,
        password=password,
        sslmode=sslmode,
        connect_timeout=15,
        options="-c default_transaction_read_only=on -c statement_timeout=45000",
    )
    try:
        with conn.transaction():
            with conn.cursor() as cur:
                cur.execute("SET LOCAL TRANSACTION READ ONLY;")
                cur.execute("SHOW transaction_read_only;")
                ro = cur.fetchone()[0]
                if ro != "on":
                    raise RuntimeError(f"Safety check failed: transaction_read_only={ro}")
                cur.execute(SQL_QUERY)
                fetched = cur.fetchall()
    finally:
        conn.close()

    rows: list[dict] = []
    for rec in fetched:
        day_val, cal_y, m_num, iso_y, iso_w, iso_d, rev_tot, rev_fj, rev_sk, checks, pts, open_cnt = rec
        d = day_val if isinstance(day_val, dt.date) else dt.date.fromisoformat(str(day_val))
        rows.append(
            {
                "day": d.isoformat(),
                "date": d,
                "cal_year": int(cal_y),
                "month_num": int(m_num),
                "iso_year": int(iso_y),
                "iso_week": int(iso_w),
                "iso_dow": int(iso_d),
                "revenue_total": Decimal(str(rev_tot)),
                "revenue_fuji": Decimal(str(rev_fj)),
                "revenue_sakura": Decimal(str(rev_sk)),
                "checks_total": int(checks),
                "points_cnt": int(pts),
                "open_checks": int(open_cnt),
            }
        )
    return rows


def load_from_csv(path: Path) -> list[dict]:
    rows: list[dict] = []
    with path.open("r", encoding="utf-8", newline="") as f:
        reader = csv.DictReader(f)
        for r in reader:
            d = dt.date.fromisoformat(r["day"])
            iso = d.isocalendar()
            rows.append(
                {
                    "day": d.isoformat(),
                    "date": d,
                    "cal_year": d.year,
                    "month_num": int(r["month_num"]),
                    "iso_year": int(iso.year),
                    "iso_week": int(r["iso_week"]),
                    "iso_dow": int(r["iso_dow"]),
                    "revenue_total": Decimal(r["revenue_total"]),
                    "revenue_fuji": Decimal(r["revenue_fuji"]),
                    "revenue_sakura": Decimal(r["revenue_sakura"]),
                    "checks_total": int(r["checks_total"]),
                    "points_cnt": int(r["points_cnt"]),
                    "open_checks": int(r.get("open_checks", 0)),
                }
            )
    return rows


def is_holiday_relaxed(d: dt.date) -> bool:
    return (d.month == 1 and d.day == 1) or (d.month == 12 and d.day == 31)


def trim_and_validate(rows: list[dict]) -> list[dict]:
    rows = sorted(rows, key=lambda r: r["date"])
    while rows and (rows[-1]["open_checks"] > 0 or (not is_holiday_relaxed(rows[-1]["date"]) and rows[-1]["points_cnt"] < 20)):
        dropped = rows.pop()
        print(
            f"Trimmed incomplete trailing day {dropped['day']}: "
            f"points={dropped['points_cnt']}, open_checks={dropped['open_checks']}"
        )

    if len(rows) < 357:
        raise RuntimeError(f"DQ FAIL: expected >= 357 closed days, got {len(rows)}")
    if rows[0]["day"] != "2026-01-01":
        raise RuntimeError(f"DQ FAIL: first day is {rows[0]['day']}, expected 2026-01-01")

    actual_dates = {r["date"] for r in rows}
    if len(actual_dates) != len(rows):
        raise RuntimeError(f"DQ FAIL: duplicate dates detected (rows={len(rows)}, unique={len(actual_dates)})")

    span = (rows[-1]["date"] - rows[0]["date"]).days + 1
    expected_dates = {rows[0]["date"] + dt.timedelta(days=i) for i in range(span)}
    missing_dates = sorted(expected_dates - actual_dates)
    unexpected_missing = [d for d in missing_dates if not is_holiday_relaxed(d)]
    if unexpected_missing:
        sample = ", ".join(d.isoformat() for d in unexpected_missing[:5])
        raise RuntimeError(f"DQ FAIL: calendar gap(s) detected: {sample}")
    if missing_dates:
        print("Note: holiday gap(s) allowed: " + ", ".join(d.isoformat() for d in missing_dates))

    by_ym: dict[str, Decimal] = defaultdict(Decimal)
    for r in rows:
        diff = abs((r["revenue_fuji"] + r["revenue_sakura"]) - r["revenue_total"])
        if diff > Decimal("0.01"):
            raise RuntimeError(f"DQ FAIL: Fuji + Sakura != Total on {r['day']} (diff={diff})")
        if is_holiday_relaxed(r["date"]):
            if r["points_cnt"] < 1:
                raise RuntimeError(f"DQ FAIL: invalid points_cnt on holiday {r['day']}: {r['points_cnt']}")
            if r["revenue_total"] < Decimal("0"):
                raise RuntimeError(f"DQ FAIL: negative revenue on holiday {r['day']}: {r['revenue_total']}")
            if r["points_cnt"] < 20 or r["revenue_total"] < Decimal("1000000"):
                print(
                    f"Note: holiday reduced activity allowed on {r['day']}: "
                    f"points={r['points_cnt']}, revenue={r['revenue_total']:,.2f}"
                )
        else:
            if r["points_cnt"] < 20:
                raise RuntimeError(f"DQ FAIL: too few points on {r['day']}: {r['points_cnt']}")
            if r["revenue_total"] < Decimal("1000000"):
                raise RuntimeError(f"DQ FAIL: suspiciously low revenue on {r['day']}: {r['revenue_total']}")
        by_ym[r["day"][:7]] += r["revenue_total"]

    for ym, expected in CONTROL_MONTHS.items():
        actual = by_ym.get(ym, Decimal("0"))
        delta = abs(actual - expected)
        print(f"DQ month {ym}: actual={actual:,.2f} | expected={expected:,.2f} | diff={actual - expected:,.2f}")
        if delta > CONTROL_TOLERANCE:
            raise RuntimeError(
                f"DQ FAIL: control month {ym} drifted beyond tolerance "
                f"({actual} vs {expected}, tol={CONTROL_TOLERANCE})"
            )

    total = sum((r["revenue_total"] for r in rows), Decimal("0"))
    print(
        f"DQ PASS: {len(rows)} days ({rows[0]['day']}..{rows[-1]['day']}), "
        f"total={total:,.2f} RUB, min_points={min(r['points_cnt'] for r in rows)}"
    )
    return rows


def build_payload(rows: list[dict], source_note: str | None = None) -> dict:
    updated_samara = dt.datetime.now(SAMARA_TZ).strftime("%d.%m.%Y %H:%M")
    compact_rows = [
        [
            r["day"],
            r["cal_year"],
            r["month_num"],
            r["iso_year"],
            r["iso_week"],
            r["iso_dow"],
            float(r["revenue_total"]),
            float(r["revenue_fuji"]),
            float(r["revenue_sakura"]),
            r["checks_total"],
            r["points_cnt"],
        ]
        for r in rows
    ]
    return {
        "meta": {
            "first_day": rows[0]["day"],
            "last_day": rows[-1]["day"],
            "days": len(rows),
            "updated_samara": updated_samara,
            "source": source_note or "PostgreSQL fuji_new (public.orders)",
        },
        "rows": compact_rows,
    }


def compute_digest(canonical_json: bytes, password: str) -> str:
    mac = hmac.new(password.encode("utf-8"), digestmod=hashlib.sha256)
    mac.update(TEMPLATE_VERSION.encode("utf-8"))
    mac.update(b"\n")
    mac.update(canonical_json)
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


def read_existing_digest(html_path: Path) -> str | None:
    if not html_path.exists():
        return None
    text = html_path.read_text(encoding="utf-8", errors="ignore")
    m = re.search(r'<meta\s+name="data-digest"\s+content="([0-9a-f]{64})"', text)
    return m.group(1) if m else None


def read_existing_days(html_path: Path) -> int | None:
    if not html_path.exists():
        return None
    text = html_path.read_text(encoding="utf-8", errors="ignore")
    m = re.search(r'<meta\s+name="data-days"\s+content="(\d+)"', text)
    return int(m.group(1)) if m else None


def decrypt_existing_rows(html_path: Path, password: str) -> list[dict] | None:
    if not html_path.exists():
        return None
    try:
        text = html_path.read_text(encoding="utf-8", errors="ignore")
        m = re.search(r"const\s+ENC_PAYLOAD\s*=\s*(\{.*?\});", text)
        if not m:
            return None
        enc = json.loads(m.group(1))
        kdf = PBKDF2HMAC(
            algorithm=hashes.SHA256(),
            length=32,
            salt=base64.b64decode(enc["salt"]),
            iterations=int(enc["iter"]),
        )
        key = kdf.derive(password.encode("utf-8"))
        pt = AESGCM(key).decrypt(
            base64.b64decode(enc["iv"]),
            base64.b64decode(enc["ct"]),
            None,
        )
        payload = json.loads(pt.decode("utf-8"))
        out: list[dict] = []
        for item in payload.get("rows", []):
            day_str, cal_y, m_num, iso_y, iso_w, iso_d, rev_tot, rev_fj, rev_sk, checks, pts = item
            d = dt.date.fromisoformat(day_str)
            out.append(
                {
                    "day": day_str,
                    "date": d,
                    "cal_year": int(cal_y),
                    "month_num": int(m_num),
                    "iso_year": int(iso_y),
                    "iso_week": int(iso_w),
                    "iso_dow": int(iso_d),
                    "revenue_total": Decimal(str(rev_tot)).quantize(Decimal("0.01")),
                    "revenue_fuji": Decimal(str(rev_fj)).quantize(Decimal("0.01")),
                    "revenue_sakura": Decimal(str(rev_sk)).quantize(Decimal("0.01")),
                    "checks_total": int(checks),
                    "points_cnt": int(pts),
                    "open_checks": 0,
                }
            )
        return out if out else None
    except Exception as exc:
        print(f"WARN: could not decrypt existing HTML cache: {exc.__class__.__name__}")
        return None


IIKO_RECON_TOLERANCE = Decimal("500.00")


def _redact(text: str, secrets: tuple[str, ...]) -> str:
    for s in secrets:
        if s:
            text = text.replace(s, "[redacted]")
    return text[:400]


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


def fetch_iiko_sales_daily(
    base_url: str, login: str, pass_sha1: str, date_from: dt.date, date_to: dt.date
) -> dict[str, dict]:
    base_url = base_url.rstrip("/")
    secrets = (pass_sha1,)
    auth_qs = urllib.parse.urlencode({"login": login, "pass": pass_sha1})
    auth_url = f"{base_url}/resto/api/auth?{auth_qs}"
    key = ""
    try:
        req = urllib.request.Request(auth_url, method="GET")
        with urllib.request.urlopen(req, timeout=30) as resp:
            key = resp.read().decode("utf-8", errors="replace").strip()
    except urllib.error.HTTPError as exc:
        body = _redact(exc.read().decode("utf-8", errors="replace"), secrets)
        raise RuntimeError(f"iiko auth HTTP {exc.code}: {body}") from None
    except Exception as exc:
        raise RuntimeError(f"iiko auth error: {_redact(str(exc), secrets)}") from None

    if not key:
        raise RuntimeError("iiko auth returned empty session key")
    secrets = (pass_sha1, key)

    try:
        olap_cfg = {
            "reportType": "SALES",
            "buildSummary": False,
            "groupByRowFields": ["OpenDate.Typed", "Department"],
            "groupByColFields": [],
            "aggregateFields": ["DishDiscountSumInt", "UniqOrderId"],
            "filters": {
                "OpenDate.Typed": {
                    "filterType": "DateRange",
                    "periodType": "CUSTOM",
                    "from": date_from.isoformat(),
                    "to": date_to.isoformat(),
                    "includeLow": True,
                    "includeHigh": True,
                },
                "DeletedWithWriteoff": {"filterType": "IncludeValues", "values": ["NOT_DELETED"]},
                "OrderDeleted": {"filterType": "IncludeValues", "values": ["NOT_DELETED"]},
            },
        }
        olap_url = f"{base_url}/resto/api/v2/reports/olap?{urllib.parse.urlencode({'key': key})}"
        req = urllib.request.Request(
            olap_url,
            data=json.dumps(olap_cfg).encode("utf-8"),
            headers={"Content-Type": "application/json", "Accept": "application/json"},
            method="POST",
        )
        try:
            with urllib.request.urlopen(req, timeout=120) as resp:
                raw = json.loads(resp.read().decode("utf-8", errors="replace"))
        except urllib.error.HTTPError as exc:
            body = _redact(exc.read().decode("utf-8", errors="replace"), secrets)
            raise RuntimeError(f"iiko OLAP HTTP {exc.code}: {body}") from None
        except Exception as exc:
            raise RuntimeError(f"iiko OLAP error: {_redact(str(exc), secrets)}") from None
    finally:
        try:
            logout_url = f"{base_url}/resto/api/logout?{urllib.parse.urlencode({'key': key})}"
            with urllib.request.urlopen(urllib.request.Request(logout_url, method="GET"), timeout=20):
                pass
        except Exception:
            pass

    data_rows = raw.get("data", []) if isinstance(raw, dict) else []
    agg: dict[str, dict] = {}
    for item in data_rows:
        day_str = str(item.get("OpenDate.Typed", ""))[:10]
        if not day_str:
            continue
        dept = str(item.get("Department", "")).strip()
        rev = Decimal(str(item.get("DishDiscountSumInt") or 0))
        chk = int(round(float(item.get("UniqOrderId") or 0)))
        if rev <= 0:
            continue
        slot = agg.setdefault(day_str, {"rev": Decimal("0"), "checks": 0, "depts": set()})
        slot["rev"] += rev
        slot["checks"] += chk
        if dept:
            slot["depts"].add(dept)

    return {
        k: {
            "rev": v["rev"].quantize(Decimal("0.01")),
            "checks": int(v["checks"]),
            "points": len(v["depts"]),
        }
        for k, v in agg.items()
    }


def trim_incomplete_trailing(rows: list[dict]) -> list[dict]:
    rows = sorted(rows, key=lambda r: r["date"])
    while rows and (
        rows[-1]["open_checks"] > 0
        or (not is_holiday_relaxed(rows[-1]["date"]) and rows[-1]["points_cnt"] < 20)
    ):
        dropped = rows.pop()
        print(
            f"Trimmed incomplete trailing day {dropped['day']}: "
            f"points={dropped['points_cnt']}, open_checks={dropped['open_checks']}"
        )
    return rows


def backfill_from_iiko(
    rows: list[dict], target_last_day: dt.date, pg_ok: bool
) -> tuple[list[dict], str | None]:
    if not rows:
        return rows, None
    last_date = rows[-1]["date"]
    gap_days = (target_last_day - last_date).days
    if gap_days < 1:
        return rows, None
    if gap_days > 7:
        print(f"iikoChain fallback skipped: gap too large ({gap_days} days, max 7).")
        return rows, None

    fuji_cfg = resolve_iiko_env("IIKO_FUJI")
    sakura_cfg = resolve_iiko_env("IIKO_SAKURA")
    missing = [name for name, cfg in (("IIKO_FUJI", fuji_cfg), ("IIKO_SAKURA", sakura_cfg)) if cfg is None]
    if missing:
        print(f"iikoChain fallback skipped: missing credentials for {', '.join(missing)}.")
        return rows, None

    assert fuji_cfg is not None and sakura_cfg is not None
    recon_day = last_date
    print(f"iikoChain fallback triggered: fetching {recon_day}..{target_last_day} (Fuji + Sakura)")
    try:
        fuji_data = fetch_iiko_sales_daily(fuji_cfg[0], fuji_cfg[1], fuji_cfg[2], recon_day, target_last_day)
        sakura_data = fetch_iiko_sales_daily(sakura_cfg[0], sakura_cfg[1], sakura_cfg[2], recon_day, target_last_day)
    except Exception as exc:
        print(f"WARN: iikoChain fallback fetch failed: {exc}")
        return rows, None

    fuji_recon = fuji_data.get(recon_day.isoformat(), {"rev": Decimal("0")})["rev"]
    sakura_recon = sakura_data.get(recon_day.isoformat(), {"rev": Decimal("0")})["rev"]
    fuji_diff = fuji_recon - rows[-1]["revenue_fuji"]
    sakura_diff = sakura_recon - rows[-1]["revenue_sakura"]
    print(
        f"iiko recon {recon_day}: fuji_diff={fuji_diff:,.2f} "
        f"(api={fuji_recon:,.2f} vs base={rows[-1]['revenue_fuji']:,.2f}) | "
        f"sakura_diff={sakura_diff:,.2f} "
        f"(api={sakura_recon:,.2f} vs base={rows[-1]['revenue_sakura']:,.2f})"
    )
    if abs(fuji_diff) > IIKO_RECON_TOLERANCE or abs(sakura_diff) > IIKO_RECON_TOLERANCE:
        print(f"WARN: iikoChain fallback aborted — recon diff exceeds {IIKO_RECON_TOLERANCE} RUB.")
        return rows, None

    appended: list[dict] = []
    for offset in range(1, gap_days + 1):
        d = recon_day + dt.timedelta(days=offset)
        ds = d.isoformat()
        fj = fuji_data.get(ds)
        sk = sakura_data.get(ds)
        fj_rev = fj["rev"] if fj else Decimal("0.00")
        sk_rev = sk["rev"] if sk else Decimal("0.00")
        fj_pts = fj["points"] if fj else 0
        fj_chk = fj["checks"] if fj else 0
        sk_chk = sk["checks"] if sk else 0
        total = (fj_rev + sk_rev).quantize(Decimal("0.01"))
        if is_holiday_relaxed(d):
            if fj_pts == 0 and total == 0:
                print(f"Note: iikoChain shows holiday closed on {ds}; skipping.")
                continue
        else:
            if fj_pts < 20 or total < Decimal("1000000"):
                print(
                    f"WARN: iikoChain incomplete data on {ds} (fuji_points={fj_pts}, total={total:,.2f}); "
                    f"stopping backfill."
                )
                break
        iso = d.isocalendar()
        appended.append(
            {
                "day": ds,
                "date": d,
                "cal_year": d.year,
                "month_num": d.month,
                "iso_year": int(iso.year),
                "iso_week": int(iso.week),
                "iso_dow": int(iso.weekday),
                "revenue_total": total,
                "revenue_fuji": fj_rev,
                "revenue_sakura": sk_rev,
                "checks_total": fj_chk + sk_chk,
                "points_cnt": fj_pts,
                "open_checks": 0,
            }
        )

    if not appended:
        return rows, None

    prefix_note = (
        f"PostgreSQL fuji_new (по {last_date.strftime('%d.%m')})"
        if pg_ok
        else f"Кэш отчёта (по {last_date.strftime('%d.%m')})"
    )
    if len(appended) == 1:
        dates_label = appended[0]["date"].strftime("%d.%m")
    else:
        dates_label = f"{appended[0]['date'].strftime('%d.%m')}–{appended[-1]['date'].strftime('%d.%m')}"
    source_note = f"{prefix_note} + резерв iikoChain API (Фуджи + Сакура) за {dates_label}"
    print(f"iikoChain fallback appended {len(appended)} day(s): {dates_label}")
    return rows + appended, source_note


def render_placeholder_html() -> str:
    return """<!doctype html>
<html lang="ru">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<meta name="robots" content="noindex, nofollow">
<title>Фуджи — матрица выручки (защищённый отчёт)</title>
<style>
  *{box-sizing:border-box}
  html{background:#edf2f3;color:#192d37;font:14px/1.45 'Segoe UI',-apple-system,BlinkMacSystemFont,Arial,sans-serif}
  body{margin:0;min-height:100vh;display:flex;align-items:center;justify-content:center;padding:18px}
  .card{width:100%;max-width:440px;background:#fff;border-top:5px solid #245d56;box-shadow:0 4px 18px rgba(19,62,57,.1);padding:26px 28px}
  .kicker{font-size:11px;font-weight:700;letter-spacing:.06em;text-transform:uppercase;color:#245d56;margin-bottom:6px}
  h1{margin:0 0 8px;font-size:20px;line-height:1.2;color:#133e39}
  p{margin:0 0 12px;color:#4b626c;font-size:13px}
  .note{background:#eef6f4;border:1px solid #d5e1df;border-left:3px solid #245d56;padding:10px 12px;font-size:12.2px;color:#214a43}
</style>
</head>
<body>
  <div class="card">
    <div class="kicker">Фуджи · Закрытый отчёт</div>
    <h1>Ожидается первый защищённый запуск</h1>
    <p>Открытая версия матрицы снята с публикации. После добавления секретов и первого запуска GitHub Actions здесь появится защищённая паролем версия с ежедневным автообновлением.</p>
    <div class="note">Данные на странице шифруются алгоритмом AES-256-GCM до публикации и расшифровываются только в вашем браузере.</div>
  </div>
</body>
</html>
"""


def render_encrypted_html(enc_obj: dict, digest: str, days_count: int) -> str:
    enc_json = json.dumps(enc_obj, separators=(",", ":"))
    return f"""<!doctype html>
<html lang="ru">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<meta name="robots" content="noindex, nofollow">
<meta name="data-digest" content="{digest}">
<meta name="data-days" content="{days_count}">
<title>Фуджи — матрица выручки после скидок</title>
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
  }}
  * {{ box-sizing: border-box; }}
  html {{
    background: var(--bg);
    color: var(--ink);
    font: 13px/1.3 'Segoe UI', -apple-system, BlinkMacSystemFont, Arial, sans-serif;
  }}
  body {{ margin: 0; padding: 10px 12px 18px; }}
  /* Auth gate */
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
  /* Main app */
  main#app {{
    display: none;
    max-width: 1460px;
    margin: 0 auto;
    background: var(--surface);
    border-top: 5px solid var(--primary);
    box-shadow: 0 2px 12px rgba(19, 62, 57, 0.08);
    padding: 14px 20px 12px;
  }}
  main#app.visible {{ display: block; }}
  .top-row {{
    display: flex;
    align-items: flex-start;
    justify-content: space-between;
    gap: 12px;
    flex-wrap: wrap;
    border-bottom: 1px solid var(--border);
    padding-bottom: 8px;
  }}
  .kicker {{
    font-size: 11px;
    font-weight: 700;
    letter-spacing: 0.06em;
    text-transform: uppercase;
    color: var(--primary);
    margin-bottom: 2px;
  }}
  h1 {{
    font-size: 20px;
    line-height: 1.15;
    color: var(--dark);
    margin: 0 0 3px;
    font-weight: 700;
  }}
  .sub {{
    font-size: 11.5px;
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
  .seg-wrap.hidden {{ display: none; }}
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
  .logout-btn {{
    border: 1px solid var(--border-strong);
    background: #fff;
    color: var(--head-ink);
    font: 600 11px/1.15 'Segoe UI', Arial, sans-serif;
    padding: 6px 9px;
    border-radius: 6px;
    cursor: pointer;
    white-space: nowrap;
  }}
  .logout-btn:hover {{ background: #f2f7f6; border-color: var(--primary); color: var(--dark); }}
  .kpi-strip {{
    display: grid;
    grid-template-columns: repeat(5, minmax(0, 1fr));
    gap: 8px;
    margin: 10px 0 10px;
  }}
  .kpi {{
    border: 1px solid var(--border);
    border-left: 3px solid var(--primary);
    background: #fbfdfd;
    padding: 6px 9px;
  }}
  .kpi.dark {{ border-left-color: var(--dark); background: #f4f9f8; }}
  .kpi-lbl {{
    font-size: 10.2px;
    color: var(--muted);
    text-transform: uppercase;
    letter-spacing: 0.03em;
    font-weight: 600;
    margin-bottom: 1px;
  }}
  .kpi-val {{
    font-size: 16.5px;
    font-weight: 700;
    color: var(--dark);
    font-variant-numeric: tabular-nums;
    line-height: 1.15;
  }}
  .kpi-sub {{
    font-size: 10.2px;
    color: var(--muted);
    margin-top: 2px;
    font-variant-numeric: tabular-nums;
    white-space: nowrap;
    overflow: hidden;
    text-overflow: ellipsis;
  }}
  .legend-bar {{
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 10px;
    flex-wrap: wrap;
    font-size: 10.5px;
    color: var(--muted);
    margin-bottom: 6px;
  }}
  .ramp-group {{
    display: inline-flex;
    align-items: center;
    gap: 10px;
    flex-wrap: wrap;
  }}
  .ramp {{
    display: inline-flex;
    align-items: center;
    gap: 4px;
    font-variant-numeric: tabular-nums;
  }}
  .ramp-tag {{
    font-weight: 700;
    font-size: 9.8px;
    padding: 0 4px;
    border-radius: 3px;
  }}
  .ramp-tag-blue {{ color: #2b5882; background: #e8f1f8; }}
  .ramp-tag-amber {{ color: #7a4b12; background: #faefd9; }}
  .ramp-box {{
    display: inline-block;
    width: 62px;
    height: 9px;
    border: 1px solid var(--border-strong);
    background: linear-gradient(90deg, #ffffff 0%, #c8e6dd 50%, #7bc0ab 100%);
  }}
  .ramp-blue {{
    border-color: #7ea3c5;
    background: linear-gradient(90deg, #ffffff 0%, #c8dfef 50%, #73a1cc 100%);
  }}
  .ramp-amber {{
    border-color: #cfa061;
    background: linear-gradient(90deg, #ffffff 0%, #f5dfb8 50%, #e2a552 100%);
  }}
  tbody td.peak-wkdy {{
    box-shadow: inset 0 0 0 1px rgba(45, 97, 140, 0.58);
    font-weight: 600;
  }}
  tbody td.peak-wknd {{
    box-shadow: inset 0 0 0 1px rgba(158, 98, 22, 0.58);
    font-weight: 600;
  }}
  .quarter-grid {{
    display: flex;
    flex-direction: column;
    gap: 9px;
  }}
  .q-block {{ border: 1px solid var(--border); }}
  .q-title {{
    display: flex;
    align-items: center;
    justify-content: space-between;
    background: #f3f8f7;
    border-bottom: 1px solid var(--border);
    padding: 3px 8px;
    font-size: 11px;
    font-weight: 700;
    color: var(--dark);
  }}
  .q-title span.q-meta {{
    font-weight: 600;
    color: var(--muted);
    font-variant-numeric: tabular-nums;
  }}
  .tbl {{
    overflow-x: auto;
    -webkit-overflow-scrolling: touch;
  }}
  table {{
    width: 100%;
    border-collapse: collapse;
    font-variant-numeric: tabular-nums;
    font-size: 10.4px;
    line-height: 1.22;
    table-layout: fixed;
  }}
  th, td {{
    padding: 2.5px 3.5px;
    border-right: 1px solid var(--border);
    border-bottom: 1px solid var(--border);
    text-align: right;
    white-space: nowrap;
    overflow: hidden;
    text-overflow: ellipsis;
  }}
  th:last-child, td:last-child {{ border-right: 0; }}
  thead tr.m-row th {{
    background: var(--primary);
    color: #fff;
    font-weight: 700;
    font-size: 10.4px;
    text-align: center;
    padding: 2.5px 4px;
    border-right: 1px solid var(--border-strong);
    border-bottom: 1px solid rgba(255,255,255,0.22);
  }}
  thead tr.m-row th.m-alt {{ background: var(--dark); }}
  thead tr.m-row th.lbl-th {{
    background: var(--dark);
    width: 44px;
    text-align: center;
  }}
  thead tr.m-row th.ytd-th {{
    background: #0e2e2a;
    width: 58px;
  }}
  thead tr.w-row th {{
    background: var(--head-bg);
    color: var(--head-ink);
    font-size: 9.6px;
    font-weight: 700;
    text-align: center;
    padding: 2px 2px;
    border-bottom: 1.5px solid var(--primary);
  }}
  thead tr.w-row th.m-start {{ border-left: 1px solid var(--border-strong); }}
  thead tr.w-row th.m-tot-th {{
    background: var(--ytd-bg);
    color: var(--dark);
    border-left: 1px solid var(--border-strong);
    border-right: 1.5px solid var(--border-strong);
    width: 52px;
  }}
  tbody th.dow {{
    text-align: left;
    font-weight: 700;
    color: var(--dark);
    background: #f8fbfb;
    padding: 2.5px 5px;
    border-right: 1.5px solid var(--border-strong);
  }}
  tbody tr.wkdy th.dow {{ border-left: 3px solid #73a1cc; }}
  tbody tr.wknd th.dow {{
    background: #fdf6eb;
    color: #7a4b12;
    border-left: 3px solid #e2a552;
  }}
  tbody td.m-start {{ border-left: 1px solid var(--border-strong); }}
  tbody td.empty {{
    background: var(--empty-bg);
    color: #b7c8c5;
    text-align: center;
  }}
  tbody td.m-tot {{
    background: var(--month-bg);
    font-weight: 700;
    color: var(--dark);
    border-left: 1px solid var(--border-strong);
    border-right: 1.5px solid var(--border-strong);
  }}
  tbody td.ytd {{
    background: var(--ytd-bg);
    font-weight: 700;
    color: var(--dark);
    border-left: 1.5px solid var(--primary);
  }}
  tbody tr.total-row th.dow {{
    background: var(--dark);
    color: #fff;
    border-top: 1.5px solid var(--primary);
    border-bottom: 0;
  }}
  tbody tr.total-row td {{
    background: var(--total-bg);
    font-weight: 700;
    color: var(--dark);
    border-top: 1.5px solid var(--primary);
    border-bottom: 0;
  }}
  tbody tr.total-row td.m-tot {{ background: var(--ytd-bg); }}
  tbody tr.total-row td.ytd {{
    background: var(--dark);
    color: #fff;
  }}
  tbody tr:not(.total-row):hover td.val-cell {{
    box-shadow: inset 0 0 0 1px rgba(19, 62, 57, 0.22);
  }}
  tbody tr:not(.total-row):hover th.dow {{ background: #dceae7; }}
  /* Vertical weeks × weekdays visuals */
  .weeks-section-title {{
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 10px;
    flex-wrap: wrap;
    margin: 12px 0 6px;
    padding: 5px 9px;
    background: #f3f8f7;
    border: 1px solid var(--border);
    border-left: 3.5px solid var(--dark);
    font-size: 11.5px;
    font-weight: 700;
    color: var(--dark);
  }}
  .weeks-section-title span.meta {{
    font-weight: 600;
    font-size: 10.4px;
    color: var(--muted);
    font-variant-numeric: tabular-nums;
  }}
  .weeks-dual {{
    display: grid;
    grid-template-columns: repeat(2, minmax(0, 1fr));
    gap: 8px;
    align-items: start;
  }}
  table.wk-tbl {{
    table-layout: fixed;
    font-size: 10px;
    line-height: 1.2;
  }}
  table.wk-tbl th, table.wk-tbl td {{ padding: 2.1px 3px; }}
  table.wk-tbl thead th {{
    background: var(--head-bg);
    color: var(--head-ink);
    font-size: 9.5px;
    font-weight: 700;
    text-align: center;
    border-bottom: 1.5px solid var(--primary);
    padding: 2.5px 2px;
  }}
  table.wk-tbl thead th.col-wkdy {{
    border-top: 2.5px solid #73a1cc;
    background: #eaf2f8;
    color: #2b5882;
  }}
  table.wk-tbl thead th.col-wknd {{
    border-top: 2.5px solid #e2a552;
    background: #fbf1e2;
    color: #7a4b12;
  }}
  table.wk-tbl thead th.wk-grp {{
    background: var(--primary);
    color: #fff;
    font-size: 10.2px;
    text-align: left;
    padding: 2.5px 6px;
    border-bottom: 1px solid rgba(255,255,255,0.2);
  }}
  table.wk-tbl thead th.wk-grp-alt {{ background: var(--dark); }}
  table.wk-tbl thead th.wk-tot-th {{
    background: var(--ytd-bg);
    color: var(--dark);
    border-left: 1.5px solid var(--border-strong);
    width: 56px;
  }}
  table.wk-tbl thead th.wk-num-th {{ width: 34px; }}
  table.wk-tbl thead th.wk-dt-th {{ width: 66px; }}
  table.wk-tbl thead th.wk-mon-th {{ width: 52px; }}
  table.wk-tbl thead th.wk-bar-th {{ width: 120px; }}
  table.wk-tbl tbody td.wk-num {{
    text-align: center;
    font-weight: 700;
    color: var(--dark);
    background: #f8fbfb;
    border-right: 1px solid var(--border-strong);
  }}
  table.wk-tbl tbody td.wk-dt {{
    text-align: center;
    color: var(--muted);
    font-size: 9.2px;
  }}
  table.wk-tbl tbody td.wk-mon {{
    text-align: center;
    color: var(--muted);
    font-size: 9.3px;
    border-right: 1px solid var(--border-strong);
  }}
  table.wk-tbl tbody td.wk-tot {{
    position: relative;
    background: var(--month-bg);
    font-weight: 700;
    color: var(--dark);
    border-left: 1.5px solid var(--border-strong);
    padding-bottom: 4px;
  }}
  .wk-inline-bar {{
    position: absolute;
    left: 2px;
    bottom: 1px;
    height: 2px;
    background: #479986;
    border-radius: 1px;
    opacity: 0.85;
  }}
  table.wk-tbl tbody td.wk-bar-cell {{
    text-align: left;
    vertical-align: middle;
    padding: 2px 5px;
    background: #fbfdfd;
  }}
  .wbar-track {{
    width: 100%;
    height: 9px;
    background: #eaf1ef;
    border-radius: 2px;
    overflow: hidden;
  }}
  .wbar-fill {{
    height: 100%;
    background: linear-gradient(90deg, #62b19e 0%, #245d56 100%);
    border-radius: 2px;
  }}
  table.wk-tbl tbody tr.wk-subtot td {{
    background: var(--total-bg);
    font-weight: 700;
    color: var(--dark);
    border-top: 1.5px solid var(--primary);
    border-bottom: 0;
  }}
  table.wk-tbl tbody tr.wk-subtot td.wk-tot {{
    background: var(--ytd-bg);
    padding-bottom: 2.5px;
  }}
  table.wk-tbl tbody tr.wk-avg td {{
    background: #f5f9f8;
    font-weight: 600;
    color: var(--head-ink);
    border-top: 1px solid var(--border-strong);
    border-bottom: 0;
  }}
  table.wk-tbl tbody tr.wk-avg td.wk-tot {{
    background: var(--ytd-bg);
    font-weight: 700;
    padding-bottom: 2.5px;
  }}
  table.wk-tbl-full {{
    font-size: 10.6px;
    table-layout: auto;
  }}
  table.wk-tbl-full th, table.wk-tbl-full td {{ padding: 2.8px 5px; }}
  table.wk-tbl-full tbody td.wk-dt, table.wk-tbl-full tbody td.wk-mon {{ font-size: 10px; }}
  .wk-summary-bar {{
    margin-top: 7px;
    border: 1px solid var(--border-strong);
    overflow-x: auto;
  }}
  table.wk-sum-tbl {{
    width: 100%;
    border-collapse: collapse;
    table-layout: fixed;
    font-size: 10.4px;
    font-variant-numeric: tabular-nums;
  }}
  table.wk-sum-tbl th, table.wk-sum-tbl td {{
    padding: 3.5px 5px;
    border-right: 1px solid var(--border);
    border-bottom: 1px solid var(--border);
    text-align: right;
    white-space: nowrap;
  }}
  table.wk-sum-tbl th:last-child, table.wk-sum-tbl td:last-child {{ border-right: 0; }}
  table.wk-sum-tbl thead th {{
    background: var(--dark);
    color: #fff;
    text-align: center;
    font-size: 9.8px;
    font-weight: 700;
  }}
  table.wk-sum-tbl thead th.lbl-s {{ text-align: left; width: 155px; padding-left: 7px; }}
  table.wk-sum-tbl thead th.tot-s {{ background: #0e2e2a; width: 92px; }}
  table.wk-sum-tbl tbody th {{
    text-align: left;
    font-weight: 700;
    color: var(--dark);
    background: #eef4f3;
    padding-left: 7px;
    border-right: 1px solid var(--border-strong);
  }}
  table.wk-sum-tbl tbody td.tot-s {{
    background: var(--ytd-bg);
    font-weight: 700;
    color: var(--dark);
    border-left: 1.5px solid var(--primary);
  }}
  table.wk-sum-tbl tbody tr:first-child td {{ font-weight: 700; color: var(--dark); }}
  table.wk-sum-tbl tbody tr:last-child td, table.wk-sum-tbl tbody tr:last-child th {{
    border-bottom: 0;
    background: #f6faf9;
    font-weight: 600;
  }}
  table.wk-sum-tbl tbody tr:last-child td.tot-s {{ background: var(--ytd-bg); font-weight: 700; }}
  /* Wide ribbon view */
  table.ribbon {{
    table-layout: auto;
    min-width: 1900px;
    font-size: 10px;
  }}
  table.ribbon th.lbl-th,
  table.ribbon th.dow {{
    position: sticky;
    left: 0;
    z-index: 2;
    min-width: 48px;
  }}
  table.ribbon th, table.ribbon td {{ padding: 4px 5px; }}
  /* Monthly summary view */
  table.monthly-sum {{
    table-layout: auto;
    font-size: 12px;
  }}
  table.monthly-sum th, table.monthly-sum td {{ padding: 6px 8px; }}
  table.monthly-sum tbody th.dow {{ min-width: 105px; }}
  .view-panel {{ display: none; }}
  .view-panel.active {{ display: block; }}
  .units-note {{ font-weight: 600; color: var(--dark); }}
  footer {{
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 10px;
    flex-wrap: wrap;
    border-top: 1px solid var(--border);
    margin-top: 9px;
    padding-top: 6px;
    font-size: 10.3px;
    color: var(--muted);
  }}
  code {{
    font-family: Consolas, 'Courier New', monospace;
    font-size: 0.94em;
    background: #f0f5f4;
    padding: 0 3px;
    border-radius: 3px;
  }}
  @media (max-width: 1120px) {{
    .kpi-strip {{ grid-template-columns: repeat(3, minmax(0, 1fr)); }}
    .weeks-dual {{ grid-template-columns: 1fr; }}
    table {{ table-layout: auto; }}
  }}
  @media (max-width: 680px) {{
    body {{ padding: 6px; }}
    main#app {{ padding: 10px 10px 12px; }}
    h1 {{ font-size: 16.5px; }}
    .kpi-strip {{ grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 6px; }}
    .kpi-val {{ font-size: 14.5px; }}
    .controls {{ justify-content: flex-start; }}
  }}
  @page {{
    size: A4 landscape;
    margin: 5.5mm 6mm;
  }}
  @media print {{
    * {{ -webkit-print-color-adjust: exact !important; print-color-adjust: exact !important; }}
    html {{ background: #fff; font-size: 10px; }}
    body {{ padding: 0; margin: 0; }}
    #auth-gate {{ display: none !important; }}
    main#app {{
      max-width: none;
      box-shadow: none;
      padding: 0;
      border-top: 3.5px solid var(--primary);
    }}
    .top-row {{ padding: 4px 0 4px; gap: 6px; }}
    .kicker {{ font-size: 7.5px; margin-bottom: 1px; }}
    h1 {{ font-size: 14px; margin-bottom: 1px; }}
    .sub {{ font-size: 8.2px; }}
    .controls {{ display: none !important; }}
    .kpi-strip {{
      display: grid !important;
      grid-template-columns: repeat(5, minmax(0, 1fr)) !important;
      gap: 5px;
      margin: 5px 0 5px;
    }}
    .kpi {{ padding: 3px 6px; }}
    .kpi-lbl {{ font-size: 7px; }}
    .kpi-val {{ font-size: 12px; }}
    .kpi-sub {{ font-size: 7px; margin-top: 1px; }}
    .legend-bar {{ font-size: 7.4px; margin-bottom: 3px; gap: 6px; }}
    .ramp-group {{ gap: 7px; }}
    .ramp-box {{ width: 46px; height: 6px; }}
    .ramp-tag {{ font-size: 6.8px; padding: 0 3px; }}
    tbody tr.wkdy th.dow {{ border-left-width: 2.5px; }}
    tbody tr.wknd th.dow {{ border-left-width: 2.5px; }}
    table.wk-tbl thead th.col-wkdy, table.wk-tbl thead th.col-wknd {{ border-top-width: 2px; }}
    #view-quarters {{ display: none !important; }}
    #view-weeks-compact {{ display: none !important; }}
    #view-weeks {{ display: none !important; }}
    #view-ribbon, #view-monthly {{ display: none !important; }}
    body[data-view="both"] #view-quarters {{ display: block !important; }}
    body[data-view="both"] #view-weeks-compact {{
      display: block !important;
      break-before: page;
      page-break-before: always;
    }}
    body[data-view="quarters"] #view-quarters {{ display: block !important; }}
    body[data-view="weeks"] #view-weeks {{ display: block !important; }}
    body[data-view="ribbon"] #view-ribbon {{ display: block !important; }}
    body[data-view="monthly"] #view-monthly {{ display: block !important; }}
    .quarter-grid {{ gap: 4px; }}
    .q-block {{ break-inside: avoid; page-break-inside: avoid; }}
    .q-title {{ padding: 1.5px 5px; font-size: 7.8px; }}
    .tbl {{ overflow: visible !important; }}
    table {{ table-layout: fixed !important; font-size: 7.7px !important; line-height: 1.15; }}
    th, td {{ padding: 1.35px 2px !important; }}
    thead tr.m-row th {{ font-size: 7.6px !important; padding: 1.5px 2px !important; }}
    thead tr.m-row th.lbl-th {{ width: 28px !important; }}
    thead tr.m-row th.ytd-th {{ width: 42px !important; }}
    thead tr.w-row th {{ font-size: 7px !important; padding: 1.2px 1px !important; }}
    thead tr.w-row th.m-tot-th {{ width: 37px !important; }}
    .weeks-section-title {{ margin: 0 0 4px; padding: 3px 6px; font-size: 9px; }}
    .weeks-section-title span.meta {{ font-size: 7.6px; }}
    .weeks-dual {{
      display: grid !important;
      grid-template-columns: repeat(2, minmax(0, 1fr)) !important;
      gap: 6px !important;
    }}
    table.wk-tbl {{ font-size: 7.5px !important; line-height: 1.16 !important; }}
    table.wk-tbl th, table.wk-tbl td {{ padding: 2.3px 2px !important; }}
    table.wk-tbl thead th {{ font-size: 7.3px !important; padding: 2.4px 2px !important; }}
    table.wk-tbl thead th.wk-grp {{ font-size: 8px !important; padding: 2.4px 5px !important; }}
    table.wk-tbl thead th.wk-num-th {{ width: 26px !important; }}
    table.wk-tbl thead th.wk-dt-th {{ width: 52px !important; }}
    table.wk-tbl thead th.wk-tot-th {{ width: 42px !important; }}
    table.wk-tbl tbody td.wk-dt {{ font-size: 6.8px !important; }}
    table.wk-tbl tbody td.wk-tot {{ padding-bottom: 3.5px !important; }}
    .wk-inline-bar {{ height: 1.8px !important; }}
    .wk-summary-bar {{ margin-top: 5px; overflow: visible !important; }}
    table.wk-sum-tbl {{ font-size: 8px !important; }}
    table.wk-sum-tbl th, table.wk-sum-tbl td {{ padding: 3px 4px !important; }}
    table.wk-sum-tbl thead th.lbl-s {{ width: 132px !important; }}
    table.wk-sum-tbl thead th.tot-s {{ width: 68px !important; }}
    table.wk-tbl-full {{ font-size: 7px !important; line-height: 1.08 !important; }}
    table.wk-tbl-full th, table.wk-tbl-full td {{ padding: 1px 3px !important; }}
    table.wk-tbl-full thead th.wk-bar-th {{ width: 120px !important; }}
    .wbar-track {{ height: 6px !important; }}
    footer {{ margin-top: 4px; padding-top: 3px; font-size: 7.2px; }}
  }}
</style>
</head>
<body data-view="both">

<section id="auth-gate" aria-label="Вход в отчёт">
  <form class="auth-card" id="auth-form" autocomplete="off">
    <div class="auth-kicker">Фуджи · Закрытый отчёт</div>
    <h2 class="auth-title">Матрица выручки после скидок</h2>
    <p class="auth-sub">Данные зашифрованы (AES-256-GCM) и обновляются автоматически каждое утро. Введите пароль для расшифровки в браузере.</p>
    <label class="auth-label" for="pw-input">Пароль доступа</label>
    <input class="auth-input" id="pw-input" type="password" placeholder="Введите пароль" autocomplete="current-password" required>
    <div class="auth-row">
      <label><input type="checkbox" id="pw-remember" checked> Запомнить на этом устройстве</label>
    </div>
    <button class="auth-btn" id="auth-submit" type="submit">Открыть отчёт</button>
    <div class="auth-err" id="auth-err" role="alert"></div>
    <div class="auth-foot">Пароль не отправляется на сервер — расшифровка выполняется локально в вашем браузере через Web Crypto API.</div>
  </form>
</section>

<main id="app">
  <header class="top-row">
    <div>
      <div class="kicker" id="kicker">Фуджи · Управленческая сводка</div>
      <h1 id="main-title">Выручка после скидок: матрица по дням недели, неделям и месяцам</h1>
      <p class="sub" id="subtitle"></p>
    </div>
    <div class="controls" aria-label="Параметры отображения">
      <div class="seg-wrap hidden" id="year-switch" role="group" aria-label="Год"></div>
      <div class="seg-wrap" role="group" aria-label="Контур">
        <button type="button" class="seg-btn active" data-contour="total">Вся сеть</button>
        <button type="button" class="seg-btn" data-contour="fuji">Только Фуджи</button>
        <button type="button" class="seg-btn" data-contour="sakura">Сакура</button>
      </div>
      <div class="seg-wrap" role="group" aria-label="Единицы">
        <button type="button" class="seg-btn active" data-unit="mln">млн ₽</button>
        <button type="button" class="seg-btn" data-unit="ths">тыс. ₽</button>
      </div>
      <div class="seg-wrap" role="group" aria-label="Вид">
        <button type="button" class="seg-btn active" data-view="both">Всё вместе</button>
        <button type="button" class="seg-btn" data-view="quarters">По кварталам</button>
        <button type="button" class="seg-btn" data-view="weeks">Недели × Пн–Вс</button>
        <button type="button" class="seg-btn" data-view="ribbon">Лента</button>
        <button type="button" class="seg-btn" data-view="monthly">По месяцам</button>
      </div>
      <div class="seg-wrap" role="group" aria-label="Подсветка">
        <button type="button" class="seg-btn active" data-heat="split">Будни / Пт–Вс</button>
        <button type="button" class="seg-btn" data-heat="single">Общая</button>
      </div>
      <a class="logout-btn" href="revenue-today.html" style="text-decoration:none" title="Онлайн-пульс выручки за сегодня из iikoChain">⚡ Пульс сегодня</a>
      <button type="button" class="logout-btn" id="logout-btn" title="Очистить сохранённый пароль и заблокировать экран">Выйти</button>
    </div>
  </header>

  <section class="kpi-strip" id="kpi-strip" aria-label="Ключевые показатели"></section>

  <div class="legend-bar">
    <div>
      <span class="units-note" id="units-note"></span> ·
      <span>Пограничные недели разнесены строго по месяцу без двойного счёта · «·» — день в другом месяце</span>
    </div>
    <div class="ramp-group" id="legend-ramps"></div>
  </div>

  <section id="view-quarters" class="view-panel active">
    <div class="quarter-grid" id="quarters-root"></div>
  </section>

  <section id="view-weeks-compact" class="view-panel active">
    <div class="weeks-section-title">
      <span id="weeks-compact-title">Календарные недели ISO × Дни недели (Пн–Вс) + Тотал по строкам</span>
      <span class="meta" id="weeks-compact-meta"></span>
    </div>
    <div class="weeks-dual" id="weeks-compact-root"></div>
    <div class="wk-summary-bar" id="weeks-summary-root"></div>
  </section>

  <section id="view-weeks" class="view-panel">
    <div class="q-block">
      <div class="q-title"><span id="weeks-full-title">Календарные недели ISO × Дни недели (Пн–Вс) + Тотал и шкала недели</span><span class="q-meta" id="weeks-full-meta"></span></div>
      <div class="tbl" id="weeks-full-root"></div>
    </div>
  </section>

  <section id="view-ribbon" class="view-panel">
    <div class="q-block">
      <div class="q-title"><span id="ribbon-title">Полная лента (календарные недели ISO + месячные итоги)</span><span class="q-meta">прокрутка по горизонтали</span></div>
      <div class="tbl" id="ribbon-root"></div>
    </div>
  </section>

  <section id="view-monthly" class="view-panel">
    <div class="q-block">
      <div class="q-title"><span id="monthly-title">Сводная матрица · Дни недели × Месяцы</span><span class="q-meta" id="monthly-meta"></span></div>
      <div class="tbl" id="monthly-root"></div>
    </div>
  </section>

  <footer>
    <div id="footer-left"></div>
    <span id="footer-right"></span>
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
    if (!window.crypto || !window.crypto.subtle) {{
      throw new Error('NO_WEBCRYPTO');
    }}
    const enc = new TextEncoder();
    const baseKey = await window.crypto.subtle.importKey(
      'raw', enc.encode(password), 'PBKDF2', false, ['deriveKey']
    );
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
    const text = new TextDecoder('utf-8').decode(plainBuf);
    return JSON.parse(text);
  }}

  function initDashboard(payload) {{
    const META = payload.meta;
    // [day, cal_year, month_num, iso_year, iso_week, iso_dow, total, fuji, sakura, checks, points]
    const ALL_ROWS = payload.rows;
    const MONTHS = ['', 'Январь', 'Февраль', 'Март', 'Апрель', 'Май', 'Июнь', 'Июль', 'Август', 'Сентябрь', 'Октябрь', 'Ноябрь', 'Декабрь'];
    const MONTHS_SHORT = ['', 'Янв', 'Фев', 'Мар', 'Апр', 'Май', 'Июн', 'Июл', 'Авг', 'Сен', 'Окт', 'Ноя', 'Дек'];
    const DOW = ['', 'Пн', 'Вт', 'Ср', 'Чт', 'Пт', 'Сб', 'Вс'];
    const DOW_FULL = ['', 'Понедельник', 'Вторник', 'Среда', 'Четверг', 'Пятница', 'Суббота', 'Воскресенье'];
    const CONTOUR_NAMES = {{
      total: 'Вся сеть (Фуджи + Сакура)',
      fuji: 'Только Фуджи',
      sakura: 'Только Сакура',
    }};

    const YEARS = Array.from(new Set(ALL_ROWS.map(r => r[1]))).sort((a, b) => a - b);
    const state = {{
      year: YEARS[YEARS.length - 1],
      contour: 'total',
      unit: 'mln',
      view: 'both',
      heat: 'split',
    }};

    const yearSwitch = document.getElementById('year-switch');
    if (YEARS.length > 1) {{
      yearSwitch.classList.remove('hidden');
      yearSwitch.innerHTML = YEARS.map(y =>
        '<button type="button" class="seg-btn' + (y === state.year ? ' active' : '') + '" data-year="' + y + '">' + y + '</button>'
      ).join('');
      yearSwitch.querySelectorAll('.seg-btn').forEach(btn => {{
        btn.addEventListener('click', () => {{
          state.year = Number(btn.dataset.year);
          yearSwitch.querySelectorAll('.seg-btn').forEach(b => b.classList.remove('active'));
          btn.classList.add('active');
          renderAll();
        }});
      }});
    }}

    function valOf(row) {{
      if (state.contour === 'fuji') return row[7];
      if (state.contour === 'sakura') return row[8];
      return row[6];
    }}

    function fmtNum(v, kind) {{
      if (state.unit === 'ths') {{
        return Math.round(v / 1000).toLocaleString('ru-RU').replace(/\\u00a0/g, ' ');
      }}
      const mln = v / 1e6;
      const dec = kind === 'day'
        ? (state.contour === 'sakura' ? 3 : 2)
        : (kind === 'kpi' ? 1 : (state.contour === 'sakura' ? 2 : 1));
      return mln.toLocaleString('ru-RU', {{ minimumFractionDigits: dec, maximumFractionDigits: dec }});
    }}

    function fmtRub(v) {{
      return Math.round(v).toLocaleString('ru-RU').replace(/\\u00a0/g, ' ') + ' ₽';
    }}

    function fmtDateRu(iso) {{
      const p = iso.split('-');
      return p[2] + '.' + p[1] + '.' + p[0];
    }}

    function daysInMonth(year, month) {{
      return new Date(Date.UTC(year, month, 0)).getUTCDate();
    }}

    function weekKey(row) {{
      return row[3] * 100 + row[4];
    }}

    function weekShortLabel(isoYear, isoWeek, isPartial) {{
      return 'Н' + String(isoWeek).padStart(2, '0') + (isPartial ? '*' : '');
    }}

    function lerpRgb(c0, c1, t) {{
      const k = Math.max(0, Math.min(1, t));
      const r = Math.round(c0[0] + (c1[0] - c0[0]) * k);
      const g = Math.round(c0[1] + (c1[1] - c0[1]) * k);
      const b = Math.round(c0[2] + (c1[2] - c0[2]) * k);
      return 'rgb(' + r + ',' + g + ',' + b + ')';
    }}

    function p95(values) {{
      if (!values.length) return 0;
      const arr = values.slice().sort((a, b) => a - b);
      const pos = 0.95 * (arr.length - 1);
      const lo = Math.floor(pos), hi = Math.ceil(pos);
      if (lo === hi) return arr[lo];
      return arr[lo] + (arr[hi] - arr[lo]) * (pos - lo);
    }}

    function heatStyleFor(v, dow, st) {{
      if (state.heat === 'single') {{
        const t = st.vMax > st.vMin ? (v - st.vMin) / (st.vMax - st.vMin) : 0;
        return {{ bg: lerpRgb([255, 255, 255], [123, 192, 171], t), cls: '' }};
      }}
      if (dow <= 4) {{
        const cap = st.wkdyP95 > st.wkdyMin ? st.wkdyP95 : st.wkdyMax;
        const t = cap > st.wkdyMin ? (v - st.wkdyMin) / (cap - st.wkdyMin) : 0;
        return {{
          bg: lerpRgb([255, 255, 255], [115, 161, 204], t),
          cls: (v > st.wkdyP95 && st.wkdyMax > st.wkdyP95) ? ' peak-wkdy' : '',
        }};
      }}
      const cap = st.wkndP95 > st.wkndMin ? st.wkndP95 : st.wkndMax;
      const t = cap > st.wkndMin ? (v - st.wkndMin) / (cap - st.wkndMin) : 0;
      return {{
        bg: lerpRgb([255, 255, 255], [226, 165, 82], t),
        cls: (v > st.wkndP95 && st.wkndMax > st.wkndP95) ? ' peak-wknd' : '',
      }};
    }}

    function monthlyHeatStyle(v, dow, mStats) {{
      if (state.heat === 'single') {{
        const t = mStats.allMax > mStats.allMin ? (v - mStats.allMin) / (mStats.allMax - mStats.allMin) : 0;
        return lerpRgb([255, 255, 255], [123, 192, 171], t);
      }}
      if (dow <= 4) {{
        const t = mStats.wdMax > mStats.wdMin ? (v - mStats.wdMin) / (mStats.wdMax - mStats.wdMin) : 0;
        return lerpRgb([255, 255, 255], [115, 161, 204], t);
      }}
      const t = mStats.weMax > mStats.weMin ? (v - mStats.weMin) / (mStats.weMax - mStats.weMin) : 0;
      return lerpRgb([255, 255, 255], [226, 165, 82], t);
    }}

    function esc(s) {{
      return String(s).replace(/&/g, '&amp;').replace(/"/g, '&quot;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
    }}

    function buildYearIndex(year) {{
      const data = ALL_ROWS.filter(r => r[1] === year);
      const activeMonths = Array.from(new Set(data.map(r => r[2]))).sort((a, b) => a - b);
      const monthWeeks = {{}};
      const cellMap = new Map();
      const segDates = new Map();
      const weekCellMap = new Map();
      const weekDates = new Map();
      const weekMonths = new Map();
      const weekMeta = new Map();

      for (const m of activeMonths) monthWeeks[m] = [];
      for (const row of data) {{
        const [day, y, m, iy, iw, d] = row;
        const wk = weekKey(row);
        cellMap.set(m + '-' + wk + '-' + d, row);
        weekCellMap.set(wk + '-' + d, row);
        if (!monthWeeks[m].includes(wk)) monthWeeks[m].push(wk);
        const sk = m + '-' + wk;
        if (!segDates.has(sk)) segDates.set(sk, []);
        segDates.get(sk).push(day);
        if (!weekDates.has(wk)) weekDates.set(wk, []);
        weekDates.get(wk).push(day);
        if (!weekMonths.has(wk)) weekMonths.set(wk, []);
        if (!weekMonths.get(wk).includes(m)) weekMonths.get(wk).push(m);
        weekMeta.set(wk, {{ isoYear: iy, isoWeek: iw }});
      }}
      for (const m of activeMonths) monthWeeks[m].sort((a, b) => a - b);
      const allWeeks = Array.from(weekDates.keys()).sort((a, b) => a - b);
      const lastRow = data[data.length - 1];
      const lastWk = weekKey(lastRow);
      const monthPartial = {{}};
      const metaLastY = Number(META.last_day.slice(0, 4));
      const metaLastM = Number(META.last_day.slice(5, 7));
      for (const m of activeMonths) {{
        const daysHave = monthWeeks[m].reduce((s, wk) => s + ((segDates.get(m + '-' + wk) || []).length), 0);
        if (year < metaLastY || (year === metaLastY && m < metaLastM)) {{
          monthPartial[m] = false;
        }} else {{
          monthPartial[m] = daysHave < daysInMonth(year, m);
        }}
      }}
      const lastWeekPartial = (weekDates.get(lastWk) || []).length < 7;

      return {{
        year, data, activeMonths, monthWeeks, cellMap, segDates,
        weekCellMap, weekDates, weekMonths, weekMeta, allWeeks,
        firstDay: data[0][0], lastDay: lastRow[0], lastWk,
        lastWeekPartial, monthPartial,
        maxPoints: Math.max(...data.map(r => r[10])),
      }};
    }}

    function fmtSegRange(idx, m, wk) {{
      const arr = idx.segDates.get(m + '-' + wk) || [];
      if (!arr.length) return '';
      const d0 = arr[0].slice(8, 10) + '.' + arr[0].slice(5, 7);
      const d1 = arr[arr.length - 1].slice(8, 10) + '.' + arr[arr.length - 1].slice(5, 7);
      return d0 === d1 ? d0 : (d0 + '–' + d1);
    }}

    function fmtWeekRange(idx, wk) {{
      const arr = idx.weekDates.get(wk) || [];
      if (!arr.length) return '';
      const d0 = arr[0].slice(8, 10) + '.' + arr[0].slice(5, 7);
      const d1 = arr[arr.length - 1].slice(8, 10) + '.' + arr[arr.length - 1].slice(5, 7);
      const star = (wk === idx.lastWk && idx.lastWeekPartial) ? '*' : '';
      return (d0 === d1 ? d0 : (d0 + '–' + d1)) + star;
    }}

    function fmtWeekMonths(idx, wk) {{
      const ms = (idx.weekMonths.get(wk) || []).slice().sort((a, b) => a - b);
      const star = (wk === idx.lastWk && idx.lastWeekPartial) ? '*' : '';
      return ms.map(m => MONTHS_SHORT[m]).join('/') + star;
    }}

    function computeStats(idx) {{
      let ytd = 0, fullM = 0, fullMCnt = 0, wknd = 0, wkdy = 0, wkndCnt = 0, wkdyCnt = 0;
      let vMin = Infinity, vMax = -Infinity, maxRow = idx.data[0];
      const monthTot = Array(13).fill(0);
      const monthCnt = Array(13).fill(0);
      const dowTot = Array(8).fill(0);
      const dowCnt = Array(8).fill(0);
      const monthDow = {{}};
      const wkdyVals = [];
      const wkndVals = [];
      for (const m of idx.activeMonths) monthDow[m] = Array(8).fill(0);

      for (const row of idx.data) {{
        const v = valOf(row);
        const m = row[2], d = row[5];
        ytd += v;
        monthTot[m] += v;
        monthCnt[m] += 1;
        dowTot[d] += v;
        dowCnt[d] += 1;
        monthDow[m][d] += v;
        if (d >= 5) {{ wknd += v; wkndCnt += 1; wkndVals.push(v); }}
        else {{ wkdy += v; wkdyCnt += 1; wkdyVals.push(v); }}
        if (v < vMin) vMin = v;
        if (v > vMax) {{ vMax = v; maxRow = row; }}
      }}

      const wkdyMin = wkdyVals.length ? Math.min(...wkdyVals) : 0;
      const wkdyMax = wkdyVals.length ? Math.max(...wkdyVals) : 0;
      const wkdyP95 = p95(wkdyVals);
      const wkndMin = wkndVals.length ? Math.min(...wkndVals) : 0;
      const wkndMax = wkndVals.length ? Math.max(...wkndVals) : 0;
      const wkndP95 = p95(wkndVals);

      let bestM = idx.activeMonths[0];
      for (const m of idx.activeMonths) {{
        if (!idx.monthPartial[m]) {{
          fullM += monthTot[m];
          fullMCnt += 1;
          if (idx.monthPartial[bestM] || monthTot[m] > monthTot[bestM]) bestM = m;
        }} else if (fullMCnt === 0 && monthTot[m] > monthTot[bestM]) {{
          bestM = m;
        }}
      }}
      const lastM = idx.activeMonths[idx.activeMonths.length - 1];
      return {{
        ytd, fullM, fullMCnt, wknd, wkdy, wkndCnt, wkdyCnt,
        vMin, vMax, wkdyMin, wkdyMax, wkdyP95, wkndMin, wkndMax, wkndP95,
        maxRow, monthTot, monthCnt, bestM, lastM,
        dowTot, dowCnt, monthDow, avgDay: ytd / idx.data.length,
      }};
    }}

    function renderKpis(idx, st) {{
      const unitTag = state.unit === 'ths' ? 'тыс. ₽' : 'млн ₽';
      const wkndShare = st.ytd > 0 ? (st.wknd / st.ytd * 100).toLocaleString('ru-RU', {{ minimumFractionDigits: 1, maximumFractionDigits: 1 }}) : '0,0';
      const avgWknd = st.wkndCnt ? st.wknd / st.wkndCnt : 0;
      const avgWkdy = st.wkdyCnt ? st.wkdy / st.wkdyCnt : 0;
      const ratio = avgWkdy ? (avgWknd / avgWkdy).toLocaleString('ru-RU', {{ minimumFractionDigits: 2, maximumFractionDigits: 2 }}) : '—';
      const pRange = fmtDateRu(idx.firstDay).slice(0, 5) + '–' + fmtDateRu(idx.lastDay);

      document.getElementById('kicker').textContent = 'Фуджи · Управленческая сводка ' + idx.year;
      document.getElementById('subtitle').textContent =
        CONTOUR_NAMES[state.contour] + ' · факт ' + pRange + ' (' + idx.data.length + ' полных дней, ' +
        idx.maxPoints + ' точки, 0 открытых чеков) · обновлено ' + META.updated_samara + ' Самара';
      document.getElementById('units-note').textContent = state.unit === 'ths'
        ? 'Единицы: тыс. ₽ (целые)'
        : ('Единицы: млн ₽ (дни — ' + (state.contour === 'sakura' ? 3 : 2) + ' знака, итоги — ' + (state.contour === 'sakura' ? 2 : 1) + ' знак)');
      const rampsEl = document.getElementById('legend-ramps');
      if (state.heat === 'split') {{
        const wdMinTxt = st.wkdyCnt ? fmtNum(st.wkdyMin, 'day') : '—';
        const wdMaxTxt = st.wkdyCnt ? (fmtNum(st.wkdyP95, 'day') + ' (P95)') : '—';
        const weMinTxt = st.wkndCnt ? fmtNum(st.wkndMin, 'day') : '—';
        const weMaxTxt = st.wkndCnt ? (fmtNum(st.wkndP95, 'day') + ' (P95)') : '—';
        rampsEl.innerHTML =
          '<span class="ramp"><span class="ramp-tag ramp-tag-blue">Пн–Чт</span>' +
            '<span>' + wdMinTxt + '</span>' +
            '<span class="ramp-box ramp-blue" aria-hidden="true"></span>' +
            '<span>' + wdMaxTxt + '</span></span>' +
          '<span class="ramp"><span class="ramp-tag ramp-tag-amber">Пт–Вс</span>' +
            '<span>' + weMinTxt + '</span>' +
            '<span class="ramp-box ramp-amber" aria-hidden="true"></span>' +
            '<span>' + weMaxTxt + '</span></span>';
      }} else {{
        rampsEl.innerHTML =
          '<span class="ramp"><span>' + fmtNum(st.vMin, 'day') + ' ' + unitTag + '</span>' +
            '<span class="ramp-box" aria-hidden="true"></span>' +
            '<span>' + fmtNum(st.vMax, 'day') + ' ' + unitTag + '</span></span>';
      }}

      const lastMName = MONTHS[st.lastM] + (idx.monthPartial[st.lastM] ? '*' : '');
      const lastWInfo = idx.weekMeta.get(idx.lastWk);
      const lastWLbl = weekShortLabel(lastWInfo.isoYear, lastWInfo.isoWeek, idx.lastWeekPartial);
      const lastMSub = idx.monthPartial[st.lastM]
        ? ('ср./день: ' + fmtNum(st.monthTot[st.lastM] / st.monthCnt[st.lastM], 'day') + ' · ' + lastWLbl + ' по ' + DOW[idx.data[idx.data.length - 1][5]] + ' ' + fmtDateRu(idx.lastDay).slice(0, 5))
        : ('ср./день: ' + fmtNum(st.monthTot[st.lastM] / st.monthCnt[st.lastM], 'day') + ' · полный месяц');

      const fullMonths = idx.activeMonths.filter(m => !idx.monthPartial[m]);
      const fullLbl = fullMonths.length > 0
        ? ('Полные месяцы (' + MONTHS_SHORT[fullMonths[0]] + (fullMonths.length > 1 ? '–' + MONTHS_SHORT[fullMonths[fullMonths.length - 1]] : '') + ')')
        : 'Полные месяцы';
      const fullVal = st.fullMCnt > 0 ? (fmtNum(st.fullM, 'kpi') + ' ' + unitTag) : '—';
      const fullSub = st.fullMCnt > 0
        ? ('пик: ' + MONTHS[st.bestM] + ' (' + fmtNum(st.monthTot[st.bestM], 'kpi') + ')')
        : 'текущий месяц ещё идёт';

      const cards = [
        {{
          cls: 'dark',
          lbl: 'Итого ' + idx.year + ' (' + pRange.slice(0, 11) + ')',
          val: fmtNum(st.ytd, 'kpi') + ' ' + unitTag,
          sub: 'средний день: ' + fmtNum(st.avgDay, 'day') + ' ' + unitTag + ' · ' + idx.data.length + ' дн.',
        }},
        {{ cls: '', lbl: fullLbl, val: fullVal, sub: fullSub }},
        {{
          cls: '',
          lbl: 'Уикенд (Пт–Вс)',
          val: wkndShare + '%',
          sub: fmtNum(avgWknd, 'day') + ' vs ' + fmtNum(avgWkdy, 'day') + ' (×' + ratio + ' к Пн–Чт)',
        }},
        {{
          cls: '',
          lbl: 'Максимум дня',
          val: fmtNum(valOf(st.maxRow), 'day') + ' ' + unitTag,
          sub: fmtDateRu(st.maxRow[0]) + ' (' + DOW[st.maxRow[5]] + ', Н' + String(st.maxRow[4]).padStart(2, '0') + ')',
        }},
        {{
          cls: '',
          lbl: lastMName + ' (01–' + fmtDateRu(idx.lastDay).slice(0, 5) + ')',
          val: fmtNum(st.monthTot[st.lastM], 'kpi') + ' ' + unitTag,
          sub: lastMSub,
        }},
      ];

      document.getElementById('kpi-strip').innerHTML = cards.map(c =>
        '<div class="kpi ' + c.cls + '">' +
          '<div class="kpi-lbl">' + esc(c.lbl) + '</div>' +
          '<div class="kpi-val">' + esc(c.val) + '</div>' +
          '<div class="kpi-sub">' + esc(c.sub) + '</div>' +
        '</div>'
      ).join('');

      document.getElementById('footer-left').innerHTML =
        '<span>Источник: <code>' + esc(META.source) + '</code> · обновлено ' + esc(META.updated_samara) + ' Самара · зашифровано AES-256-GCM</span>';
      document.getElementById('footer-right').textContent =
        '* ' + lastWLbl + ' и ' + lastMName + ' закрыты по ' + DOW_FULL[idx.data[idx.data.length - 1][5]].toLowerCase() + ' ' +
        fmtDateRu(idx.lastDay) + '. Печать: в «Всё вместе» — 2 листа A4 landscape, отдельно — по 1 листу.';
    }}

    function buildMatrixTable(idx, months, st, showYtd, extraClass) {{
      let mHead = '<th class="lbl-th" rowspan="2">День</th>';
      let wHead = '';
      for (const m of months) {{
        const weeks = idx.monthWeeks[m];
        const altCls = (m % 2 === 0) ? ' m-alt' : '';
        const dCnt = weeks.reduce((s, wk) => s + ((idx.segDates.get(m + '-' + wk) || []).length), 0);
        const mLabel = MONTHS[m] + (idx.monthPartial[m] ? '*' : '');
        mHead += '<th class="' + altCls + '" colspan="' + (weeks.length + 1) + '">' + mLabel + ' <span style="opacity:.8;font-weight:500">(' + dCnt + ' дн.)</span></th>';
        for (let wi = 0; wi < weeks.length; wi++) {{
          const wk = weeks[wi];
          const wm = idx.weekMeta.get(wk);
          const isPart = (wk === idx.lastWk && idx.lastWeekPartial);
          const wLbl = weekShortLabel(wm.isoYear, wm.isoWeek, isPart);
          const tip = mLabel + ', ' + wLbl + ': ' + fmtSegRange(idx, m, wk);
          wHead += '<th class="' + (wi === 0 ? 'm-start' : '') + '" title="' + esc(tip) + '">' + wLbl + '</th>';
        }}
        wHead += '<th class="m-tot-th" title="Итог за ' + esc(mLabel) + '">Мес.</th>';
      }}
      if (showYtd) {{
        mHead += '<th class="ytd-th" rowspan="2" title="Итого за ' + idx.year + '">' + idx.year + '</th>';
      }}

      let body = '';
      const colTotals = {{}};
      for (const m of months) {{
        for (const wk of idx.monthWeeks[m]) colTotals[m + '-' + wk] = 0;
        colTotals['m-' + m] = 0;
      }}

      for (let d = 1; d <= 7; d++) {{
        body += '<tr class="' + (d >= 5 ? 'wknd' : 'wkdy') + '"><th class="dow">' + DOW[d] + '</th>';
        for (const m of months) {{
          const weeks = idx.monthWeeks[m];
          let mRowSum = 0;
          for (let wi = 0; wi < weeks.length; wi++) {{
            const wk = weeks[wi];
            const clsStart = wi === 0 ? ' m-start' : '';
            const row = idx.cellMap.get(m + '-' + wk + '-' + d);
            if (row) {{
              const v = valOf(row);
              mRowSum += v;
              colTotals[m + '-' + wk] += v;
              const hs = heatStyleFor(v, d, st);
              const tip = fmtDateRu(row[0]) + ' (' + DOW_FULL[d] + ', Н' + String(row[4]).padStart(2, '0') + '): ' +
                fmtRub(v) + ' · Фуджи ' + fmtRub(row[7]) + ' + Сакура ' + fmtRub(row[8]) + ' · ' + row[9] + ' чек.';
              body += '<td class="val-cell' + clsStart + hs.cls + '" style="background:' + hs.bg + '" title="' + esc(tip) + '">' + fmtNum(v, 'day') + '</td>';
            }} else {{
              body += '<td class="empty' + clsStart + '">·</td>';
            }}
          }}
          colTotals['m-' + m] += mRowSum;
          body += '<td class="m-tot" title="' + esc(DOW_FULL[d] + ', ' + MONTHS[m] + ': ' + fmtRub(mRowSum)) + '">' + fmtNum(mRowSum, 'tot') + '</td>';
        }}
        if (showYtd) {{
          body += '<td class="ytd" title="' + esc(DOW_FULL[d] + ' за ' + idx.year + ': ' + fmtRub(st.dowTot[d])) + '">' + fmtNum(st.dowTot[d], 'tot') + '</td>';
        }}
        body += '</tr>';
      }}

      body += '<tr class="total-row"><th class="dow">Тотал</th>';
      for (const m of months) {{
        const weeks = idx.monthWeeks[m];
        for (let wi = 0; wi < weeks.length; wi++) {{
          const wk = weeks[wi];
          const v = colTotals[m + '-' + wk];
          const wm = idx.weekMeta.get(wk);
          const wLbl = weekShortLabel(wm.isoYear, wm.isoWeek, wk === idx.lastWk && idx.lastWeekPartial);
          body += '<td class="' + (wi === 0 ? 'm-start' : '') + '" title="' + esc(MONTHS[m] + ', ' + wLbl + ' (' + fmtSegRange(idx, m, wk) + '): ' + fmtRub(v)) + '">' + fmtNum(v, 'tot') + '</td>';
        }}
        const mv = colTotals['m-' + m];
        body += '<td class="m-tot" title="' + esc('Итого ' + MONTHS[m] + ': ' + fmtRub(mv)) + '">' + fmtNum(mv, 'tot') + '</td>';
      }}
      if (showYtd) {{
        body += '<td class="ytd" title="' + esc('Итого ' + idx.year + ': ' + fmtRub(st.ytd)) + '">' + fmtNum(st.ytd, 'tot') + '</td>';
      }}
      body += '</tr>';

      return '<table' + (extraClass ? ' class="' + extraClass + '"' : '') + '>' +
        '<thead><tr class="m-row">' + mHead + '</tr><tr class="w-row">' + wHead + '</tr></thead>' +
        '<tbody>' + body + '</tbody></table>';
    }}

    function renderQuarters(idx, st) {{
      const unitTag = state.unit === 'ths' ? 'тыс. ₽' : 'млн ₽';
      const qDefs = [
        {{ title: 'I квартал · Январь — Март', ms: [1, 2, 3] }},
        {{ title: 'II квартал · Апрель — Июнь', ms: [4, 5, 6] }},
        {{ title: 'III квартал · Июль — Сентябрь', ms: [7, 8, 9] }},
        {{ title: 'IV квартал · Октябрь — Декабрь', ms: [10, 11, 12] }},
      ].map(q => ({{
        title: q.title,
        months: q.ms.filter(m => idx.activeMonths.includes(m)),
      }})).filter(q => q.months.length > 0);

      const html = qDefs.map((q, qi) => {{
        const showYtd = qi === qDefs.length - 1;
        const title = showYtd ? (q.title + ' + Итого ' + idx.year) : q.title;
        const qSum = q.months.reduce((s, m) => s + st.monthTot[m], 0);
        const qDays = q.months.reduce((s, m) => s + st.monthCnt[m], 0);
        return '<div class="q-block">' +
          '<div class="q-title"><span>' + esc(title) + '</span>' +
          '<span class="q-meta">итого: ' + fmtNum(qSum, 'kpi') + ' ' + unitTag + ' · ' + qDays + ' дн.</span></div>' +
          '<div class="tbl">' + buildMatrixTable(idx, q.months, st, showYtd, '') + '</div>' +
        '</div>';
      }}).join('');
      document.getElementById('quarters-root').innerHTML = html;
    }}

    function buildVerticalWeekTable(idx, weeks, st, opts) {{
      const includeMonth = !!opts.includeMonth;
      const includeBar = !!opts.includeBar;
      const maxWeekTot = opts.maxWeekTot;
      const spanBase = includeMonth ? 12 : 10;

      let head = '';
      if (opts.groupTitle) {{
        head += '<tr><th class="wk-grp' + (opts.groupAlt ? ' wk-grp-alt' : '') + '" colspan="' + spanBase + '">' + esc(opts.groupTitle) + '</th></tr>';
      }}
      head += '<tr><th class="wk-num-th">Нед.</th><th class="wk-dt-th">Даты</th>';
      if (includeMonth) head += '<th class="wk-mon-th">Месяц</th>';
      for (let d = 1; d <= 7; d++) head += '<th class="' + (d >= 5 ? 'col-wknd' : 'col-wkdy') + '">' + DOW[d] + '</th>';
      head += '<th class="wk-tot-th">Тотал</th>';
      if (includeBar) head += '<th class="wk-bar-th">Шкала недели</th>';
      head += '</tr>';

      const dowSums = Array(8).fill(0);
      const dowCnts = Array(8).fill(0);
      let grandSum = 0, fullWeekSum = 0, fullWeekCnt = 0;
      let body = '';

      for (const wk of weeks) {{
        const wm = idx.weekMeta.get(wk);
        const isPart = (wk === idx.lastWk && idx.lastWeekPartial);
        const wLbl = weekShortLabel(wm.isoYear, wm.isoWeek, isPart);
        const dCount = (idx.weekDates.get(wk) || []).length;
        let wTot = 0, cells = '';
        for (let d = 1; d <= 7; d++) {{
          const row = idx.weekCellMap.get(wk + '-' + d);
          if (row) {{
            const v = valOf(row);
            wTot += v;
            dowSums[d] += v;
            dowCnts[d] += 1;
            const hs = heatStyleFor(v, d, st);
            const tip = fmtDateRu(row[0]) + ' (' + DOW_FULL[d] + ', ' + wLbl + '): ' +
              fmtRub(v) + ' · Фуджи ' + fmtRub(row[7]) + ' + Сакура ' + fmtRub(row[8]) + ' · ' + row[9] + ' чек.';
            cells += '<td class="val-cell' + hs.cls + '" style="background:' + hs.bg + '" title="' + esc(tip) + '">' + fmtNum(v, 'day') + '</td>';
          }} else {{
            cells += '<td class="empty">·</td>';
          }}
        }}
        grandSum += wTot;
        if (dCount === 7) {{ fullWeekSum += wTot; fullWeekCnt += 1; }}
        const pct = maxWeekTot > 0 ? Math.max(2, Math.round(wTot / maxWeekTot * 100)) : 0;
        const totTip = wLbl + ' (' + fmtWeekRange(idx, wk) + ', ' + fmtWeekMonths(idx, wk) + ', ' + dCount + ' дн.): ' +
          fmtRub(wTot) + ' · ср./день ' + fmtRub(wTot / dCount);
        const inlineBar = includeBar ? '' : ('<span class="wk-inline-bar" style="width:calc(' + pct + '% - 4px)"></span>');

        body += '<tr>' +
          '<td class="wk-num" title="' + esc(wLbl + ' · ' + fmtWeekMonths(idx, wk) + ' · ' + dCount + ' дн.') + '">' + wLbl + '</td>' +
          '<td class="wk-dt">' + fmtWeekRange(idx, wk) + '</td>' +
          (includeMonth ? '<td class="wk-mon">' + fmtWeekMonths(idx, wk) + '</td>' : '') +
          cells +
          '<td class="wk-tot" title="' + esc(totTip) + '">' + fmtNum(wTot, 'tot') + inlineBar + '</td>' +
          (includeBar ? '<td class="wk-bar-cell"><div class="wbar-track" title="' + esc(pct + '% от пиковой недели') + '"><div class="wbar-fill" style="width:' + pct + '%"></div></div></td>' : '') +
          '</tr>';
      }}

      const colSpanLbl = includeMonth ? 3 : 2;
      body += '<tr class="wk-subtot"><td class="wk-num" style="text-align:left;padding-left:5px" colspan="' + colSpanLbl + '">' + esc(opts.subtotLabel) + '</td>';
      for (let d = 1; d <= 7; d++) {{
        body += '<td title="' + esc(DOW_FULL[d] + ': ' + fmtRub(dowSums[d])) + '">' + fmtNum(dowSums[d], 'tot') + '</td>';
      }}
      body += '<td class="wk-tot" title="' + esc(fmtRub(grandSum)) + '">' + fmtNum(grandSum, 'tot') + '</td>';
      if (includeBar) body += '<td class="wk-bar-cell"></td>';
      body += '</tr>';

      if (opts.showAvgRow) {{
        body += '<tr class="wk-avg"><td class="wk-num" style="text-align:left;padding-left:5px" colspan="' + colSpanLbl + '">Ср. день / полн. нед.*</td>';
        for (let d = 1; d <= 7; d++) {{
          const avgD = dowCnts[d] ? dowSums[d] / dowCnts[d] : 0;
          body += '<td title="' + esc('Средний ' + DOW_FULL[d] + ': ' + fmtRub(avgD)) + '">' + fmtNum(avgD, 'day') + '</td>';
        }}
        const avgFW = fullWeekCnt ? fullWeekSum / fullWeekCnt : 0;
        body += '<td class="wk-tot" title="' + esc('Средняя полная 7-дневная неделя: ' + fmtRub(avgFW)) + '">' + fmtNum(avgFW, 'tot') + '</td>';
        if (includeBar) body += '<td class="wk-bar-cell" style="font-size:8.8px;color:#4b626c">полн. 7-дн.</td>';
        body += '</tr>';
      }}

      return '<table class="wk-tbl' + (opts.extraClass ? ' ' + opts.extraClass : '') + '">' +
        '<thead>' + head + '</thead><tbody>' + body + '</tbody></table>';
    }}

    function renderWeeks(idx, st) {{
      const unitTag = state.unit === 'ths' ? 'тыс. ₽' : 'млн ₽';
      let maxWeekTot = 0, peakWk = idx.allWeeks[0], fullSum = 0, fullCnt = 0;
      for (const wk of idx.allWeeks) {{
        let s = 0;
        for (let d = 1; d <= 7; d++) {{
          const r = idx.weekCellMap.get(wk + '-' + d);
          if (r) s += valOf(r);
        }}
        if (s > maxWeekTot) {{ maxWeekTot = s; peakWk = wk; }}
        if ((idx.weekDates.get(wk) || []).length === 7) {{ fullSum += s; fullCnt += 1; }}
      }}
      const avgFull = fullCnt ? fullSum / fullCnt : 0;
      const pm = idx.weekMeta.get(peakWk);
      const metaTxt = 'пик: ' + weekShortLabel(pm.isoYear, pm.isoWeek, false) + ' (' + fmtNum(maxWeekTot, 'tot') + ' ' + unitTag + ')' +
        (fullCnt ? (' · ср. полн. нед.: ' + fmtNum(avgFull, 'tot') + ' ' + unitTag) : '');
      document.getElementById('weeks-compact-meta').textContent = metaTxt;
      document.getElementById('weeks-full-meta').textContent = metaTxt;

      const splitAt = Math.ceil(idx.allWeeks.length / 2);
      const wH1 = idx.allWeeks.slice(0, splitAt);
      const wH2 = idx.allWeeks.slice(splitAt);
      const sumWeeks = ws => ws.reduce((acc, wk) => acc + [1,2,3,4,5,6,7].reduce((s, d) => {{
        const r = idx.weekCellMap.get(wk + '-' + d); return s + (r ? valOf(r) : 0);
      }}, 0), 0);
      const lblRange = ws => {{
        if (!ws.length) return '';
        const a = idx.weekMeta.get(ws[0]), b = idx.weekMeta.get(ws[ws.length - 1]);
        const bPart = (ws[ws.length - 1] === idx.lastWk && idx.lastWeekPartial);
        return weekShortLabel(a.isoYear, a.isoWeek, false) + '–' + weekShortLabel(b.isoYear, b.isoWeek, bPart);
      }};

      let compactHtml = '<div class="q-block"><div class="tbl">' +
        buildVerticalWeekTable(idx, wH1, st, {{
          includeMonth: false, includeBar: false, maxWeekTot,
          groupTitle: 'Недели ' + lblRange(wH1) + ' (' + fmtNum(sumWeeks(wH1), 'kpi') + ' ' + unitTag + ')',
          groupAlt: false, subtotLabel: 'Итого ' + lblRange(wH1), showAvgRow: false,
        }}) + '</div></div>';
      if (wH2.length) {{
        compactHtml += '<div class="q-block"><div class="tbl">' +
          buildVerticalWeekTable(idx, wH2, st, {{
            includeMonth: false, includeBar: false, maxWeekTot,
            groupTitle: 'Недели ' + lblRange(wH2) + ' (' + fmtNum(sumWeeks(wH2), 'kpi') + ' ' + unitTag + ')',
            groupAlt: true, subtotLabel: 'Итого ' + lblRange(wH2), showAvgRow: false,
          }}) + '</div></div>';
      }}
      document.getElementById('weeks-compact-root').innerHTML = compactHtml;

      let sHead = '<th class="lbl-s">Итоги по дням недели</th>';
      let sTot = '<th>Итого ' + idx.year + ' (' + unitTag + ')</th>';
      let sAvg = '<th>Средний день (' + unitTag + ')</th>';
      let sShr = '<th>Доля дня недели</th>';
      for (let d = 1; d <= 7; d++) {{
        sHead += '<th>' + DOW_FULL[d] + '</th>';
        sTot += '<td title="' + esc(fmtRub(st.dowTot[d])) + '">' + fmtNum(st.dowTot[d], 'tot') + '</td>';
        sAvg += '<td title="' + esc(st.dowCnt[d] + ' дн.') + '">' + (st.dowCnt[d] ? fmtNum(st.dowTot[d] / st.dowCnt[d], 'day') : '—') + '</td>';
        sShr += '<td>' + (st.ytd > 0 ? (st.dowTot[d] / st.ytd * 100).toLocaleString('ru-RU', {{ minimumFractionDigits: 1, maximumFractionDigits: 1 }}) : '0,0') + '%</td>';
      }}
      sHead += '<th class="tot-s">Тотал ' + idx.year + '</th>';
      sTot += '<td class="tot-s" title="' + esc(fmtRub(st.ytd)) + '">' + fmtNum(st.ytd, 'tot') + '</td>';
      sAvg += '<td class="tot-s">' + fmtNum(st.avgDay, 'day') + '</td>';
      sShr += '<td class="tot-s">100,0%</td>';
      document.getElementById('weeks-summary-root').innerHTML =
        '<table class="wk-sum-tbl"><thead><tr>' + sHead + '</tr></thead><tbody>' +
        '<tr>' + sTot + '</tr><tr>' + sAvg + '</tr><tr>' + sShr + '</tr></tbody></table>';

      document.getElementById('weeks-full-root').innerHTML = buildVerticalWeekTable(idx, idx.allWeeks, st, {{
        includeMonth: true, includeBar: true, maxWeekTot,
        groupTitle: '', subtotLabel: 'Итого ' + idx.year + ' (' + lblRange(idx.allWeeks) + ')',
        showAvgRow: true, extraClass: 'wk-tbl-full',
      }});
    }}

    function renderRibbon(idx, st) {{
      document.getElementById('ribbon-title').textContent = 'Полная лента · ' + idx.year + ' (календарные недели ISO + месячные итоги)';
      document.getElementById('ribbon-root').innerHTML = buildMatrixTable(idx, idx.activeMonths, st, true, 'ribbon');
    }}

    function renderMonthly(idx, st) {{
      const unitTag = state.unit === 'ths' ? 'тыс. ₽' : 'млн ₽';
      document.getElementById('monthly-title').textContent = 'Сводная матрица · Дни недели × Месяцы ' + idx.year;
      document.getElementById('monthly-meta').textContent = CONTOUR_NAMES[state.contour] + ' · ' + unitTag;
      const mStats = {{ allMin: Infinity, allMax: -Infinity, wdMin: Infinity, wdMax: -Infinity, weMin: Infinity, weMax: -Infinity }};
      for (let d = 1; d <= 7; d++) {{
        for (const m of idx.activeMonths) {{
          const v = st.monthDow[m][d];
          if (v < mStats.allMin) mStats.allMin = v;
          if (v > mStats.allMax) mStats.allMax = v;
          if (d <= 4) {{
            if (v < mStats.wdMin) mStats.wdMin = v;
            if (v > mStats.wdMax) mStats.wdMax = v;
          }} else {{
            if (v < mStats.weMin) mStats.weMin = v;
            if (v > mStats.weMax) mStats.weMax = v;
          }}
        }}
      }}
      let head = '<th class="lbl-th">День недели</th>';
      for (const m of idx.activeMonths) {{
        head += '<th class="' + (m % 2 === 0 ? 'm-alt' : '') + '">' + MONTHS_SHORT[m] + (idx.monthPartial[m] ? '*' : '') + '</th>';
      }}
      head += '<th class="ytd-th">Итого ' + idx.year + '</th><th class="ytd-th">Ср. день</th><th class="ytd-th">Доля %</th>';

      let body = '';
      for (let d = 1; d <= 7; d++) {{
        body += '<tr class="' + (d >= 5 ? 'wknd' : 'wkdy') + '"><th class="dow">' + DOW_FULL[d] + '</th>';
        for (const m of idx.activeMonths) {{
          const v = st.monthDow[m][d];
          body += '<td class="val-cell" style="background:' + monthlyHeatStyle(v, d, mStats) + '" title="' + esc(DOW_FULL[d] + ', ' + MONTHS[m] + ': ' + fmtRub(v)) + '">' + fmtNum(v, 'tot') + '</td>';
        }}
        const dy = st.dowTot[d];
        const da = st.dowCnt[d] ? dy / st.dowCnt[d] : 0;
        const ds = (st.ytd > 0 ? (dy / st.ytd * 100).toLocaleString('ru-RU', {{ minimumFractionDigits: 1, maximumFractionDigits: 1 }}) : '0,0') + '%';
        body += '<td class="ytd" title="' + esc(fmtRub(dy)) + '">' + fmtNum(dy, 'tot') + '</td>';
        body += '<td class="m-tot" title="' + esc(fmtRub(da)) + '">' + fmtNum(da, 'day') + '</td>';
        body += '<td class="m-tot">' + ds + '</td></tr>';
      }}
      body += '<tr class="total-row"><th class="dow">Тотал</th>';
      for (const m of idx.activeMonths) {{
        body += '<td class="m-tot" title="' + esc(fmtRub(st.monthTot[m])) + '">' + fmtNum(st.monthTot[m], 'tot') + '</td>';
      }}
      body += '<td class="ytd" title="' + esc(fmtRub(st.ytd)) + '">' + fmtNum(st.ytd, 'tot') + '</td>';
      body += '<td class="m-tot">' + fmtNum(st.avgDay, 'day') + '</td>';
      body += '<td class="m-tot">100,0%</td></tr>';

      document.getElementById('monthly-root').innerHTML =
        '<table class="monthly-sum"><thead><tr class="m-row">' + head + '</tr></thead><tbody>' + body + '</tbody></table>';
    }}

    function renderAll() {{
      const idx = buildYearIndex(state.year);
      const st = computeStats(idx);
      renderKpis(idx, st);
      renderQuarters(idx, st);
      renderWeeks(idx, st);
      renderRibbon(idx, st);
      renderMonthly(idx, st);
      document.body.dataset.view = state.view;
      document.getElementById('view-quarters').classList.toggle('active', state.view === 'both' || state.view === 'quarters');
      document.getElementById('view-weeks-compact').classList.toggle('active', state.view === 'both');
      document.getElementById('view-weeks').classList.toggle('active', state.view === 'weeks');
      document.getElementById('view-ribbon').classList.toggle('active', state.view === 'ribbon');
      document.getElementById('view-monthly').classList.toggle('active', state.view === 'monthly');
    }}

    document.querySelectorAll('.controls .seg-btn[data-contour], .controls .seg-btn[data-unit], .controls .seg-btn[data-view], .controls .seg-btn[data-heat]').forEach(btn => {{
      btn.addEventListener('click', () => {{
        const group = btn.dataset.contour ? 'contour' : (btn.dataset.unit ? 'unit' : (btn.dataset.view ? 'view' : 'heat'));
        state[group] = btn.dataset[group];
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
        showErr('Браузер заблокировал Web Crypto API. Откройте страницу по HTTPS (через ссылку GitHub Pages), а не как локальный файл file://.');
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
    parser = argparse.ArgumentParser(description="Build encrypted Fuji revenue matrix HTML.")
    parser.add_argument("--from-csv", type=Path, help="Read daily rows from local CSV instead of PostgreSQL.")
    parser.add_argument("--out", type=Path, help="Output HTML path (defaults to OUT_HTML env or revenue-matrix-2026.html).")
    parser.add_argument("--placeholder", action="store_true", help="Write clean placeholder HTML without secrets/data.")
    parser.add_argument("--force", action="store_true", help="Rewrite output even if digest matches or day count drops.")
    parser.add_argument("--source-note", type=str, help="Override metadata source note shown in report footer.")
    parser.add_argument(
        "--test-iiko-fallback",
        action="store_true",
        help="Verify configured read-only iikoChain contours against latest fuji_new day without modifying HTML.",
    )
    args = parser.parse_args()

    out_path = args.out or Path(os.environ.get("OUT_HTML", "revenue-matrix-2026.html"))
    out_path.parent.mkdir(parents=True, exist_ok=True)

    if args.placeholder:
        out_path.write_text(render_placeholder_html(), encoding="utf-8")
        print(f"Wrote placeholder HTML: {out_path}")
        return 0

    if args.test_iiko_fallback:
        rows = load_from_csv(args.from_csv) if args.from_csv else fetch_from_pg()
        rows = trim_and_validate(rows)
        check_day = rows[-1]["date"]
        ds = check_day.isoformat()
        print(f"Testing iikoChain fallback reconciliation on {ds}")
        for prefix, field in (("IIKO_FUJI", "revenue_fuji"), ("IIKO_SAKURA", "revenue_sakura")):
            cfg = resolve_iiko_env(prefix)
            if cfg is None:
                print(f"SKIP {prefix}: secrets not configured yet")
                continue
            data = fetch_iiko_sales_daily(cfg[0], cfg[1], cfg[2], check_day, check_day)
            info = data.get(ds, {"rev": Decimal("0.00"), "checks": 0, "points": 0})
            expected = rows[-1][field]
            diff = info["rev"] - expected
            print(
                f"{prefix} {ds}: actual={info['rev']:,.2f} | expected={expected:,.2f} | "
                f"diff={diff:,.2f} | points={info['points']} | checks={info['checks']}"
            )
            if abs(diff) > IIKO_RECON_TOLERANCE:
                raise RuntimeError(
                    f"iikoChain reconciliation FAIL for {prefix} on {ds}: diff={diff:,.2f} > {IIKO_RECON_TOLERANCE}"
                )
        return 0

    report_password = require_env("REPORT_PASSWORD")
    if len(report_password) < 6:
        raise RuntimeError("REPORT_PASSWORD must be at least 6 characters long.")

    pg_ok = True
    if args.from_csv:
        rows = load_from_csv(args.from_csv)
    else:
        try:
            rows = fetch_from_pg()
        except Exception as pg_err:
            cached = decrypt_existing_rows(out_path, report_password)
            if cached is None:
                raise
            pg_ok = False
            print(f"WARN: PostgreSQL unavailable ({pg_err}); using encrypted HTML cache ({len(cached)} days).")
            rows = cached

    rows = trim_incomplete_trailing(rows)
    auto_source_note: str | None = None
    if not args.from_csv and not args.source_note:
        target_last_day = dt.datetime.now(SAMARA_TZ).date() - dt.timedelta(days=1)
        if rows and rows[-1]["date"] < target_last_day:
            rows, auto_source_note = backfill_from_iiko(rows, target_last_day, pg_ok)

    rows = trim_and_validate(rows)

    existing_days = read_existing_days(out_path)
    if not args.force and existing_days is not None and len(rows) < existing_days:
        print(
            f"SKIP: fetched {len(rows)} days < existing {existing_days} days — "
            f"refusing to downgrade newer report."
        )
        return 0

    payload = build_payload(rows, source_note=args.source_note or auto_source_note)
    canonical = json.dumps(payload, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    # Exclude updated_samara timestamp from digest so backup cron runs don't churn commits when data is unchanged
    digest_basis = json.dumps(
        {
            "first_day": payload["meta"]["first_day"],
            "last_day": payload["meta"]["last_day"],
            "source": payload["meta"]["source"],
            "rows": payload["rows"],
        },
        ensure_ascii=False,
        separators=(",", ":"),
    ).encode("utf-8")
    digest = compute_digest(digest_basis, report_password)

    existing_digest = read_existing_digest(out_path)
    if not args.force and existing_digest == digest:
        print(f"UNCHANGED: data and template digest match existing {out_path}")
        return 0

    enc_obj = encrypt_payload(canonical, report_password)
    html = render_encrypted_html(enc_obj, digest, len(rows))
    out_path.write_text(html, encoding="utf-8")
    print(f"WROTE encrypted HTML: {out_path} ({out_path.stat().st_size:,} bytes, days={len(rows)}, digest={digest[:12]}...)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
