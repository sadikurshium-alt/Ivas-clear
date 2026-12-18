# SMS ZONE — one-file Telegram bot
# Run: python bot.py

import ctypes
import csv
import hashlib
import hmac
import io
import json
import os
import queue
from concurrent.futures import ThreadPoolExecutor, as_completed
from decimal import Decimal, InvalidOperation
import re
import secrets
import socket
import sqlite3
import ssl
import sys
import threading
import time
import http.client
import http.cookiejar
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
import zipfile
from datetime import datetime, timedelta, timezone
from pathlib import Path


def _read_vps_cpus():
    host_cpus = float(os.cpu_count() or 2)
    for path, mode in (("/sys/fs/cgroup/cpu.max", "v2"), ("/sys/fs/cgroup/cpu/cpu.cfs_quota_us", "v1")):
        try:
            raw = Path(path).read_text().strip()
            if mode == "v2":
                parts = raw.split()
                if len(parts) >= 2 and parts[0] != "max" and int(parts[1]) > 0:
                    cg = float(parts[0]) / float(parts[1])
                    if cg > 0:
                        return max(1.0, min(host_cpus, cg))
            else:
                quota = int(raw)
                period = int(Path("/sys/fs/cgroup/cpu/cpu.cfs_period_us").read_text().strip())
                if quota > 0 and period > 0:
                    return max(1.0, min(host_cpus, quota / float(period)))
        except Exception:
            pass
    return max(1.0, host_cpus)


def _read_vps_ram_mb():
    ram_mb = 2048.0
    try:
        pages = os.sysconf("SC_PHYS_PAGES")
        psize = os.sysconf("SC_PAGE_SIZE")
        if pages > 0 and psize > 0:
            ram_mb = (pages * psize) / (1024.0 * 1024.0)
    except Exception:
        try:
            for line in Path("/proc/meminfo").read_text().splitlines():
                if line.startswith("MemTotal:"):
                    ram_mb = int(line.split()[1]) / 1024.0
                    break
        except Exception:
            pass
    for path in ("/sys/fs/cgroup/memory.max", "/sys/fs/cgroup/memory/memory.limit_in_bytes"):
        try:
            raw = Path(path).read_text().strip()
            if raw.isdigit():
                val = int(raw)
                if 64 * 1024 * 1024 <= val < (1 << 50):
                    ram_mb = min(ram_mb, val / (1024.0 * 1024.0))
                    break
        except Exception:
            pass
    return max(256, int(round(ram_mb)))


def _detect_vps_profile(cpus=None, ram_mb=None):
    c = max(1.0, float(_read_vps_cpus() if cpus is None else cpus))
    r_mb = max(256, int(round(_read_vps_ram_mb() if ram_mb is None else ram_mb)))
    ram_gb = max(0.25, r_mb / 1024.0)
    power = round(max(1.0, min(12.0, (c * 0.7) + (ram_gb * 0.35))), 2)
    return {
        "cpus": int(round(c)) if c >= 1 else 1,
        "ram_mb": r_mb,
        "power": power,
        "update_workers": max(24, min(256, int(round(20 * power + c * 4)))),
        "panel_workers": max(12, min(96, int(round(8 * power + c * 2)))),
        "otp_send_workers": max(12, min(96, int(round(8 * power + c * 2)))),
        "ack_workers": max(8, min(48, int(round(4 * power + c)))),
        "bc_workers": max(24, min(160, int(round(12 * power + c * 4)))),
        "bc_batch": max(28, min(150, int(round(14 * power)))),
        "tg_pool_size": max(16, min(96, int(round(8 * power)))),
        "db_cache_kb": max(32768, min(524288, int(r_mb * 64))),
        "db_mmap_bytes": max(134217728, min(1073741824, int(r_mb * 262144))),
        "poll_gap": round(max(0.05, min(0.30, 0.31 - 0.025 * power)), 3),
        "otp_loop_sleep": round(max(0.05, min(0.20, 0.21 - 0.015 * power)), 3),
        "v1_base_gap": round(max(0.5, min(1.5, 1.55 - 0.10 * power)), 2),
        "v1_deep_span": max(20, min(60, int(round(62 - 3.8 * power)))),
        "soty_deep_span": max(15, min(45, int(round(44 - 2.5 * power)))),
    }


VPS_PROFILE = _detect_vps_profile()
try:
    sys.setswitchinterval(0.002 if VPS_PROFILE["power"] >= 3.0 else 0.004)
except Exception:
    pass

HERE = Path(__file__).resolve().parent
ENV_PATH = HERE / ".env"
BRAND = 'SMS ZONE'
_OLD_DB = Path(os.environ.get("LOCALAPPDATA", str(HERE))) / "FOX SMS" / "foxsms.db"
DB_PATH = HERE / "testy.db"
def _box():
    return HERE / "d.bin"
OWNER_ID = "8593304479"
MICRO = 1_000_000
_SEAT = ""
_SEAT_UNTIL = 0
_FAILS = {}
_GATE_HITS = []
_GATE_TRIES = []
_GATE_SALT = b""
_GATE_HASH = b""
_GATE_ITER = 0
_GATE_LEN = 0
_ADMIN_ID = ""
_OTP_BOTS = []
_OTP_TURN = 0
_OTP_SEND = {}
_BOT_LINK = ""
_BOT_TOKEN = ""
_ALT_CACHE = {}
_ALT_LOCK = threading.Lock()
_OTP_POLL_AT = 0
_PING_AT = {}
_CARD_AT = {}


def _dpapi(data, lock):
    class DATA_BLOB(ctypes.Structure):
        _fields_ = [("cbData", ctypes.c_uint32), ("pbData", ctypes.POINTER(ctypes.c_char))]
    src = ctypes.create_string_buffer(data, len(data))
    incoming = DATA_BLOB(len(data), ctypes.cast(src, ctypes.POINTER(ctypes.c_char)))
    outgoing = DATA_BLOB()
    call = ctypes.windll.crypt32.CryptProtectData if lock else ctypes.windll.crypt32.CryptUnprotectData
    if not call(ctypes.byref(incoming), None, None, None, None, 0, ctypes.byref(outgoing)):
        raise OSError("io")
    try:
        return ctypes.string_at(outgoing.pbData, outgoing.cbData)
    finally:
        ctypes.windll.kernel32.LocalFree(outgoing.pbData)


def _read_box():
    raw = _box().read_bytes()
    if os.name == "nt":
        raw = _dpapi(raw, False)
    return json.loads(raw.decode())


def _write_box(packed):
    raw = json.dumps(packed).encode()
    if os.name == "nt":
        raw = _dpapi(raw, True)
    path = _box()
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(raw)
    if os.name != "nt":
        os.chmod(path, 0o600)


def load_vault():
    global _GATE_SALT, _GATE_HASH, _GATE_ITER, _GATE_LEN, _OTP_BOTS, _ADMIN_ID, _BOT_TOKEN, OWNER_ID
    path = _box()
    if not path.exists():
        print("Vault d.bin not found. Run set_token.py or configure via SMS ZONE Studio.", flush=True)
        raise SystemExit("Stop.")
    try:
        packed = _read_box()
    except (OSError, json.JSONDecodeError, UnicodeError):
        print("Vault d.bin could not be read.", flush=True)
        raise SystemExit("Stop.")
    token = str(packed.get("a") or "").strip()
    _BOT_TOKEN = token
    _ADMIN_ID = str(packed.get("g") or "").strip()
    try:
        _GATE_SALT = bytes.fromhex(str(packed.get("c") or ""))
        _GATE_HASH = bytes.fromhex(str(packed.get("d") or ""))
        _GATE_ITER = int(packed.get("e") or 0)
        _GATE_LEN = int(packed.get("f") or 0)
    except ValueError:
        raise SystemExit("Stop.")
    _OTP_BOTS = [str(item).strip() for item in (packed.get("b") or []) if str(item).strip()]
    if not token or not _ADMIN_ID.isdigit() or len(_GATE_SALT) < 16 or len(_GATE_HASH) != 32 or not 100_000 <= _GATE_ITER <= 1_000_000 or _GATE_LEN < 8:
        print("Vault d.bin configuration is incomplete.", flush=True)
        raise SystemExit("Stop.")
    OWNER_ID = _ADMIN_ID
    return token


def load_env():
    if not ENV_PATH.exists():
        return
    for raw in ENV_PATH.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if not line or line.startswith("#") or "=" not in line:
            continue
        key, value = line.split("=", 1)
        os.environ.setdefault(key.strip(), value.strip().strip("'\""))


def now():
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def today():
    return datetime.now(timezone.utc).strftime("%Y-%m-%d")


BD = timezone(timedelta(hours=6))
OTP_BTN = "TODAY'S OTP Download"
REF_BTN = "Refer & Earn"


def bd_day():
    return datetime.now(BD).strftime("%Y-%m-%d")


def bd_bounds():
    start = datetime.now(BD).replace(hour=0, minute=0, second=0, microsecond=0)
    end = start + timedelta(days=1)
    fmt = "%Y-%m-%dT%H:%M:%SZ"
    return start.astimezone(timezone.utc).strftime(fmt), end.astimezone(timezone.utc).strftime(fmt)


def dollars_to_micro(value):
    text = str(value).strip().replace(",", "").replace("$", "")
    if not re.fullmatch(r"-?\d+(\.\d{1,6})?", text):
        raise ValueError("Enter a valid amount, for example 50 or 50.00")
    negative = text.startswith("-")
    whole, _, frac = text.lstrip("-").partition(".")
    frac = (frac + "000000")[:6]
    micro = int(whole) * MICRO + int(frac)
    return -micro if negative else micro


def format_usd(micro):
    micro = int(micro or 0)
    sign = "-" if micro < 0 else ""
    value = abs(micro)
    whole = value // MICRO
    frac = f"{value % MICRO:06d}".rstrip("0")
    if len(frac) < 2:
        frac = f"{value % MICRO:06d}"[:2]
    return f"{sign}${whole:,}.{frac}"


def format_count(value):
    return f"{int(value or 0):,}"


def esc(value):
    return str(value or "").replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def message_html(text, entities):
    text = text or ""
    units = text.encode("utf-16-le")
    opens, closes = {}, {}
    for ent in entities or []:
        start = int(ent.get("offset") or 0)
        end = start + int(ent.get("length") or 0)
        kind = ent.get("type")
        pair = None
        if kind == "custom_emoji" and str(ent.get("custom_emoji_id") or "").isdigit():
            pair = (f'<tg-emoji emoji-id="{ent["custom_emoji_id"]}">', "</tg-emoji>")
        elif kind == "bold":
            pair = ("<b>", "</b>")
        elif kind == "italic":
            pair = ("<i>", "</i>")
        elif kind == "underline":
            pair = ("<u>", "</u>")
        elif kind == "strikethrough":
            pair = ("<s>", "</s>")
        elif kind == "code":
            pair = ("<code>", "</code>")
        elif kind == "pre":
            pair = ("<pre>", "</pre>")
        elif kind == "spoiler":
            pair = ("<tg-spoiler>", "</tg-spoiler>")
        elif kind == "blockquote":
            pair = ("<blockquote>", "</blockquote>")
        elif kind == "text_link" and str(ent.get("url") or "").startswith("http"):
            pair = (f'<a href="{esc(ent["url"])}">', "</a>")
        if not pair:
            continue
        opens.setdefault(start, []).append(pair[0])
        closes.setdefault(end, []).insert(0, pair[1])
    out = []
    count = len(units) // 2
    for i in range(count):
        out.extend(closes.get(i, []))
        out.extend(opens.get(i, []))
        out.append(esc(units[i * 2:i * 2 + 2].decode("utf-16-le", "replace")))
    out.extend(closes.get(count, []))
    return "".join(out)[:3500]


def xlsx_bytes(sheets):
    def col(n):
        out = ""
        while n:
            n, rem = divmod(n - 1, 26)
            out = chr(65 + rem) + out
        return out

    def sheet_xml(rows):
        body = []
        for r, row in enumerate(rows, 1):
            cells = []
            for c, value in enumerate(row, 1):
                ref = f"{col(c)}{r}"
                if isinstance(value, (int, float)) and not isinstance(value, bool):
                    cells.append(f'<c r="{ref}"><v>{value}</v></c>')
                else:
                    text = esc(value)
                    cells.append(f'<c r="{ref}" t="inlineStr"><is><t>{text}</t></is></c>')
            body.append(f'<row r="{r}">{"".join(cells)}</row>')
        return (
            '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
            '<worksheet xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main">'
            f'<sheetData>{"".join(body)}</sheetData></worksheet>'
        )

    used = []
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", compression=zipfile.ZIP_DEFLATED) as book:
        overrides = []
        rels = []
        for i, (name, rows) in enumerate(sheets, 1):
            title = re.sub(r"[\[\]\:\*\?\/\\]", " ", str(name))[:31] or f"Sheet{i}"
            used.append(title)
            book.writestr(f"xl/worksheets/sheet{i}.xml", sheet_xml(rows))
            overrides.append(
                f'<Override PartName="/xl/worksheets/sheet{i}.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.worksheet+xml"/>'
            )
            rels.append(f'<Relationship Id="rId{i}" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/worksheet" Target="worksheets/sheet{i}.xml"/>')
        book.writestr(
            "[Content_Types].xml",
            '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
            '<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">'
            '<Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/>'
            '<Default Extension="xml" ContentType="application/xml"/>'
            '<Override PartName="/xl/workbook.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.sheet.main+xml"/>'
            + "".join(overrides) + "</Types>",
        )
        book.writestr(
            "_rels/.rels",
            '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
            '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
            '<Relationship Id="rId1" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/officeDocument" Target="xl/workbook.xml"/>'
            "</Relationships>",
        )
        sheets_xml = "".join(
            f'<sheet name="{esc(title)}" sheetId="{i}" r:id="rId{i}"/>' for i, title in enumerate(used, 1)
        )
        book.writestr(
            "xl/workbook.xml",
            '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
            '<workbook xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main" xmlns:r="http://schemas.openxmlformats.org/officeDocument/2006/relationships">'
            f"<sheets>{sheets_xml}</sheets></workbook>",
        )
        book.writestr(
            "xl/_rels/workbook.xml.rels",
            '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
            '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
            + "".join(rels) + "</Relationships>",
        )
    return buf.getvalue()


def inline(rows):
    return {"inline_keyboard": rows}


ICONS = {
    "phone": ("5411604122321302582", "📞"),
    "live": ("5244837092042750681", "📈"),
    "wallet": ("5472363448404809929", "👛"),
    "chart": ("5253742260054409879", "✉️"),
    "top": ("5373012449597335010", "👤"),
    "gear": ("5341715473882955310", "⚙️"),
    "support": ("5458603043203327669", "🔔"),
    "traffic": ("5231200819986047254", "📊"),
    "spark": ("5438496463044752972", "⭐️"),
    "crown": ("5217822164362739968", "👑"),
    "trophy": ("5409008750893734809", "🏆"),
    "medal": ("5334644364280866007", "🏅"),
    "sim": ("5431736674147114227", "🗂"),
    "link": ("5271604874419647061", "🔗"),
    "cal": ("5413879192267805083", "🗓"),
    "pulse": ("5244837092042750681", "📈"),
    "cash": ("5409048419211682843", "💵"),
    "ok": ("5206607081334906820", "✔️"),
    "people": ("5372926953978341366", "👥"),
    "mega": ("5424818078833715060", "📣"),
    "mail": ("5253742260054409879", "✉️"),
    "lock": ("5296369303661067030", "🔒"),
    "cross": ("5210952531676504517", "❌"),
    "star": ("5438496463044752972", "⭐️"),
    "key": ("5330115548900501467", "🔑"),
    "sync": ("5375338737028841420", "🔄"),
    "pen": ("5395444784611480792", "✏️"),
    "plus": ("5397916757333654639", "➕"),
    "globe": ("5399898266265475100", "🌍"),
    "down": ("5470177992950946662", "👇"),
    "down_arrow": ("5406745015365943482", "⬇️"),
    "thumbs": ("5469770542288478598", "👍"),
    "id": ("5422683699130933153", "🪪"),
    "pin": ("5397782960512444700", "📌"),
    "gem": ("5471952986970267163", "💎"),
    "bag": ("5375296873982604963", "💰"),
    "rocket": ("5445284980978621387", "🚀"),
    "chat": ("5465300082628763143", "💬"),
    "dev": ("5190498849440931467", "👨‍💻"),
    "gift": ("5199749070830197566", "🎁"),
    "mobile": ("5407025283456835913", "📱"),
    "shield": ("5251203410396458957", "🛡"),
    "clock": ("5413704112220949842", "⏰"),
    "copy": ("5334882760735598374", "📝"),
    "share": ("5433614747381538714", "📤"),
    "green": ("5416081784641168838", "🟢"),
    "red": ("5411225014148014586", "🔴"),
    "bot": ("5372981976804366741", "🤖"),
    "search": ("5188311512791393083", "🔎"),
    "mobile_arrow": ("5406809207947142040", "📲"),
    "inbox": ("5406631276042002796", "📨"),
    "arrow_r": ("5416117059207572332", "➡️"),
    "speaker": ("5332757031096958807", "🔊"),
    "trash": ("5445267414562389170", "🗑"),
    "tag": ("5222444124698853913", "🔖"),
    "ok_green": ("5427009714745517609", "✅"),
    "bkash": ("6305079211061154131", "🕊️"),
    "nagad": ("6305348514100548822", "💰"),
    "binance": ("5339209257386521166", "🤫"),
}


APPS = {
    "paypal": ("5388595952451859597", "💳"),
    "facebook": ("5244837092042750681", "📈"),
    "instagram": ("5244837092042750681", "📈"),
    "whatsapp": ("5467539229468793355", "📞"),
    "telegram": ("5361600266225326825", "✈️"),
    "google": ("4956560549287560231", "🌐"),
    "microsoft": ("5449428597922079323", "🧰"),
    "tiktok": ("5188621441926438751", "🎵"),
    "binance": ("5339209257386521166", "🤫"),
    "other": ("5389003351574732026", "⭐️"),
}

_FLAG_CUSTOM = {
    '🇦🇩': '5229127072336589200', '🇦🇪': '5449495646656537594', '🇦🇫': '5341723801824541640', '🇦🇬': '5233687283927892876', '🇦🇮': '5454237677098384174', '🇦🇱': '5442808872202942144',
    '🇦🇲': '5411455658186778270', '🇦🇴': '5221978936791017415', '🇦🇶': '5222477234601732139', '🇦🇷': '5262873863036872166', '🇦🇸': '5233381108594260837', '🇦🇹': '5409096965227031137',
    '🇦🇺': '5382062173323276195', '🇦🇼': '5231044964212817289', '🇦🇽': '5467839726855666731', '🇦🇿': '5224254431939275524', '🇧🇦': '5382033281078275575', '🇧🇧': '5222119223307807441',
    '🇧🇩': '5222131025877936317', '🇧🇪': '5411564862025244994', '🇧🇫': '5474323070183285988', '🇧🇬': '5408875181705799521', '🇧🇭': '5229186179676517309', '🇧🇮': '5357542359649237058',
    '🇧🇯': '5429270924832548299', '🇧🇱': '5233616700435348314', '🇧🇲': '5454179609140544421', '🇧🇳': '5467415349727083629', '🇧🇴': '5357272214796255046', '🇧🇶': '5233482856369504645',
    '🇧🇷': '5202074005346983800', '🇧🇸': '5429268893313017179', '🇧🇹': '5420163176098446088', '🇧🇼': '5422594827667653377', '🇧🇾': '5382219601054544127', '🇧🇿': '5231366665853224722',
    '🇨🇦': '5382084502858249131', '🇨🇨': '5467863456549978285', '🇨🇩': '5269407491841603689', '🇨🇫': '5422628135139031178', '🇨🇬': '5422479718249151727', '🇨🇭': '5442703336266543270',
    '🇨🇮': '5411283953984218884', '🇨🇰': '5454192094610473874', '🇨🇱': '5222427035023977899', '🇨🇲': '5474681124426884947', '🇨🇳': '5431782733376399004', '🇨🇴': '5341564321098907092',
    '🇨🇷': '5269494559418629149', '🇨🇺': '5357035553508308603', '🇨🇻': '5233184244473283152', '🇨🇼': '5233622988267472134', '🇨🇽': '5467797026290809748', '🇨🇾': '5228997115216149309',
    '🇨🇿': '5429496861587156146', '🇩🇪': '5409360418520967565', '🇩🇯': '5458586718032634511', '🇩🇰': '5381854399985366436', '🇩🇲': '5231486851923069595', '🇩🇴': '5427236235615683748',
    '🇩🇿': '5269400778807720624', '🇪🇨': '5359624993586034294', '🇪🇪': '5411174505332615466', '🇪🇬': '5226476858471626962', '🇪🇭': '5431541386279135269', '🇪🇷': '5420548035232937623',
    '🇪🇸': '5201957744877248121', '🇪🇹': '5269679685393989166', '🇪🇺': '5228784522924930237', '🇫🇮': '5382151560182642075', '🇫🇯': '5454336104863908516', '🇫🇰': '5454214681843481342',
    '🇫🇲': '5231007765501067757', '🇫🇴': '5228851794997688064', '🇫🇷': '5202132623060640759', '🇬🇦': '5408983586680350780', '🇬🇧': '5202196682497859879', '🇬🇩': '5467787680441976258',
    '🇬🇪': '5440371950708864925', '🇬🇫': '5233523014313720667', '🇬🇬': '5229073617173624053', '🇬🇭': '5188676065320511388', '🇬🇮': '5226496954623603888', '🇬🇱': '5221969376193816323',
    '🇬🇲': '5420472705801536529', '🇬🇳': '5408977500711691863', '🇬🇵': '5467664243081886165', '🇬🇶': '5447111931217324976', '🇬🇷': '5381889099026149370', '🇬🇸': '5454396500694024535',
    '🇬🇹': '5357434603214748263', '🇬🇺': '5233385291892407085', '🇬🇼': '5429574437286454077', '🇬🇾': '5420413662886117194', '🇭🇰': '5222395857856374392', '🇭🇳': '5224205572391315540',
    '🇭🇷': '5262677003210860950', '🇭🇹': '5357490485034236365', '🇭🇺': '5409065547541260699', '🇮🇨': '5233582259092601024', '🇮🇩': '5291937150814661333', '🇮🇪': '5411194670204069594',
    '🇮🇱': '5332299462461107995', '🇮🇲': '5226538255029121667', '🇮🇳': '5447419223242449630', '🇮🇴': '5454408067040952538', '🇮🇶': '5229059314932528805', '🇮🇷': '5271878966347601947',
    '🇮🇸': '5226903563472483349', '🇮🇹': '5449723275628259037', '🇯🇪': '5229188988585130961', '🇯🇲': '5420144630429667484', '🇯🇴': '5460834231468959552', '🇯🇵': '5456261908069885892',
    '🇰🇪': '5269725950781699509', '🇰🇬': '5427268877367130483', '🇰🇭': '5357374413543062283', '🇰🇮': '5231365287168721267', '🇰🇲': '5422342777511886475', '🇰🇳': '5231087492978982103',
    '🇰🇵': '5341271404329317987', '🇰🇷': '5456531898304047227', '🇰🇼': '5429154466794317724', '🇰🇾': '5454177075109839093', '🇰🇿': '5228718354658769982', '🇱🇦': '5426971433702012873',
    '🇱🇧': '5427118703835625983', '🇱🇨': '5222280134257551597', '🇱🇮': '5226703795953612903', '🇱🇰': '5341732791191091574', '🇱🇷': '5422520224085720580', '🇱🇸': '5422515422312281871',
    '🇱🇹': '5411197345968695511', '🇱🇺': '5411158944666101440', '🇱🇻': '5269650286342846979', '🇱🇾': '5222284437814783192', '🇲🇦': '5260720207520867861', '🇲🇨': '5289959262540277451',
    '🇲🇩': '5442607966517736672', '🇲🇪': '5440827745523216914', '🇲🇬': '5429165814097913547', '🇲🇭': '5469803287119150148', '🇲🇰': '5442634591020003500', '🇲🇱': '5411259459785730007',
    '🇲🇲': '5188162778073935826', '🇲🇳': '5420481703758019034', '🇲🇴': '5420505321783179067', '🇲🇵': '5230969196694748793', '🇲🇶': '5470045239806802915', '🇲🇷': '5422465115360345921',
    '🇲🇸': '5454038304716504375', '🇲🇹': '5226954282741283529', '🇲🇺': '5269757084999628216', '🇲🇻': '5233344051616430964', '🇲🇼': '5341341330691863561', '🇲🇽': '5382126374494417411',
    '🇲🇾': '5339498171246588311', '🇲🇿': '5429106139822303027', '🇳🇦': '5420229786746239476', '🇳🇨': '5233223766762338378', '🇳🇪': '5339240099546673885', '🇳🇫': '5233192645429312298',
    '🇳🇬': '5411568100430587798', '🇳🇮': '5426842228200847679', '🇳🇱': '5411124743841524806', '🇳🇴': '5382300771641470186', '🇳🇵': '5413521039239955481', '🇳🇷': '5233464284930915439',
    '🇳🇺': '5454251094576218954', '🇳🇿': '5269712902671055050', '🇴🇲': '5269663308683688305', '🇵🇦': '5269271835299560112', '🇵🇪': '5409100220812239915', '🇵🇫': '5467450310760874001',
    '🇵🇬': '5426911591922678926', '🇵🇭': '5460873607729129032', '🇵🇰': '5269660289321679111', '🇵🇱': '5291847690940852675', '🇵🇲': '5231258308123313128', '🇵🇳': '5454181382962036548',
    '🇵🇷': '5269767070798592290', '🇵🇸': '5449405314904369668', '🇵🇹': '5382075788369605892', '🇵🇼': '5222244507503833341', '🇵🇾': '5426992955783134297', '🇶🇦': '5228799250367788944',
    '🇷🇪': '5420322107068267129', '🇷🇴': '5411159898148840778', '🇷🇸': '5384313376136507326', '🇷🇺': '5449408995691341691', '🇷🇼': '5359528550095402400', '🇸🇦': '5202079966761590204',
    '🇸🇧': '5233325407163398971', '🇸🇨': '5231446105568329752', '🇸🇩': '5431435781623260953', '🇸🇪': '5384542551296455687', '🇸🇬': '5292144120993686909', '🇸🇭': '5454076894997659542',
    '🇸🇮': '5440874620796284751', '🇸🇰': '5381967160056755878', '🇸🇱': '5411093944631044380', '🇸🇲': '5228954998766843234', '🇸🇳': '5474274146210817219', '🇸🇴': '5474375863921288686',
    '🇸🇷': '5467524222853071645', '🇸🇸': '5458535642281552190', '🇸🇹': '5429484951642842713', '🇸🇻': '5427301849831061043', '🇸🇽': '5461113820955027461', '🇸🇾': '5308002793812955097',
    '🇸🇿': '5422587427438998925', '🇹🇨': '5454045923988488117', '🇹🇩': '5411229867461060921', '🇹🇫': '5233379493686558144', '🇹🇬': '5426845148778609404', '🇹🇭': '5341471408071390957',
    '🇹🇯': '5427304285077516492', '🇹🇰': '5231066898610798438', '🇹🇱': '5422602597263489621', '🇹🇲': '5422512652058379683', '🇹🇳': '5357130455105679545', '🇹🇴': '5467490150877508877',
    '🇹🇷': '5226948110873278599', '🇹🇹': '5420380776321533161', '🇹🇻': '5454304115947487098', '🇹🇼': '5222365101595568847', '🇹🇿': '5269360178481872158', '🇺🇦': '5447309366568953338',
    '🇺🇬': '5267090670518025063', '🇺🇳': '5228760535532582734', '🇺🇸': '5202021044105257611', '🇺🇾': '5269256068474616775', '🇺🇿': '5449829434334912605', '🇻🇦': '5443067545198277083',
    '🇻🇨': '5467396563540131322', '🇻🇪': '5228751795274136090', '🇻🇬': '5453884806880315764', '🇻🇮': '5231484597065237155', '🇻🇳': '5474542319673812606', '🇻🇺': '5469952197930267656',
    '🇼🇫': '5231000034559934302', '🇼🇸': '5233271161726450295', '🇽🇰': '5442767700646442025', '🇾🇪': '5408878892557542535', '🇾🇹': '5467780911573514412', '🇿🇦': '5341547124049852736',
    '🇿🇲': '5339279432857171449', '🇿🇼': '5357255314099943456',
}

_ALT_CACHE.update({eid: flag_ch for flag_ch, eid in _FLAG_CUSTOM.items()})
_ALT_CACHE.update({
    "4956560549287560231": "🌐",
    "5188311512791393083": "🔎",
    "5188621441926438751": "🎵",
    "5190498849440931467": "👨\u200d💻",
    "5199749070830197566": "🎁",
    "5206607081334906820": "✔️",
    "5210952531676504517": "❌",
    "5215668805199473901": "📣",
    "5217686069734034873": "🤖",
    "5217822164362739968": "👑",
    "5222444124698853913": "🔖",
    "5231200819986047254": "📊",
    "5244837092042750681": "📈",
    "5251203410396458957": "🛡",
    "5253742260054409879": "✉️",
    "5271604874419647061": "🔗",
    "5296369303661067030": "🔒",
    "5330115548900501467": "🔑",
    "5332757031096958807": "🔊",
    "5334644364280866007": "🏅",
    "5334882760735598374": "📝",
    "5339209257386521166": "🤫",
    "5341715473882955310": "⚙️",
    "5361600266225326825": "✈️",
    "5372926953978341366": "👥",
    "5372981976804366741": "🤖",
    "5373012449597335010": "👤",
    "5375296873982604963": "💰",
    "5375338737028841420": "🔄",
    "5388595952451859597": "💳",
    "5389003351574732026": "⭐️",
    "5395444784611480792": "✏️",
    "5397782960512444700": "📌",
    "5397916757333654639": "➕",
    "5399898266265475100": "🌍",
    "5406631276042002796": "📨",
    "5406745015365943482": "⬇️",
    "5406809207947142040": "📲",
    "5407025283456835913": "📱",
    "5409008750893734809": "🏆",
    "5409048419211682843": "💵",
    "5411225014148014586": "🔴",
    "5411604122321302582": "📞",
    "5413704112220949842": "⏰",
    "5413879192267805083": "🗓",
    "5416081784641168838": "🟢",
    "5416117059207572332": "➡️",
    "5422683699130933153": "🪪",
    "5424818078833715060": "📣",
    "5427009714745517609": "✅",
    "5431736674147114227": "🗂",
    "5433614747381538714": "📤",
    "5438496463044752972": "⭐️",
    "5445267414562389170": "🗑",
    "5445284980978621387": "🚀",
    "5449428597922079323": "🧰",
    "5458603043203327669": "🔔",
    "5465300082628763143": "💬",
    "5467539229468793355": "📞",
    "5469770542288478598": "👍",
    "5470177992950946662": "👇",
    "5471952986970267163": "💎",
    "5472363448404809929": "👛",
    "6305079211061154131": "🕊️",
    "6305348514100548822": "💰",
})


def _flag_id(saved_icon, plain_flag):
    raw = str(saved_icon or "").strip()
    if raw.isdigit():
        return raw
    pair = _FLAG_PAIR.search(raw)
    key = pair.group(0) if pair else str(plain_flag or "").strip()
    return _FLAG_CUSTOM.get(key, "")


def _flag_mark(saved_icon, plain_flag):
    raw = str(saved_icon or "").strip()
    fb = str(plain_flag or "🌍")
    if raw.isdigit():
        return sticker(raw, fb)
    pair = _FLAG_PAIR.search(raw)
    picked = pair.group(0) if pair else fb
    fid = _FLAG_CUSTOM.get(picked)
    if fid:
        return sticker(fid, picked)
    return picked


def _alt_for(aid):
    aid = str(aid or "")
    if not aid.isdigit():
        return ""
    with _ALT_LOCK:
        return _ALT_CACHE.get(aid) or ""


def sticker(aid, fb="✨"):
    aid = str(aid or "")
    if not aid.isdigit():
        return str(fb or "✨")
    alt = _alt_for(aid)
    if not alt and _BOT_TOKEN:
        try:
            res = Telegram(_BOT_TOKEN).call("getCustomEmojiStickers", {"custom_emoji_ids": [aid]}, timeout=8)
        except Exception:
            res = {}
        if res.get("ok"):
            for item in res.get("result") or []:
                eid = str(item.get("custom_emoji_id") or "")
                got = str(item.get("emoji") or "")
                if eid and got:
                    with _ALT_LOCK:
                        _ALT_CACHE[eid] = got
        alt = _alt_for(aid)
    # A mismatched fallback is shown as a dead emoji. Use the official alt.
    if not alt:
        return str(fb or "✨")
    return f'<tg-emoji emoji-id="{aid}">{alt}</tg-emoji>'


def emo(key):
    aid, fb = ICONS.get(key, ICONS["spark"])
    return sticker(aid, fb)


def app_emo(slug):
    aid, fb = APPS.get(slug or "", APPS["other"])
    return sticker(aid, fb)


def _fb_for(aid, default="✨"):
    aid = str(aid or "")
    cache = getattr(_fb_for, "map", None)
    if cache is None:
        cache = {}
        for table in (ICONS, APPS):
            for eid, fb in table.values():
                cache.setdefault(str(eid), fb)
        _fb_for.map = cache
    if aid in cache:
        return cache[aid]
    alt = _alt_for(aid)
    return alt or default


_SC_TABLE = str.maketrans(
    "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ",
    "ᴀʙᴄᴅᴇғɢʜɪᴊᴋʟᴍɴᴏᴘǫʀsᴛᴜᴠᴡxʏᴢᴀʙᴄᴅᴇғɢʜɪᴊᴋʟᴍɴᴏᴘǫʀsᴛᴜᴠᴡxʏᴢ",
)
_BS_TABLE = str.maketrans(
    "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789",
    "𝗔𝗕𝗖𝗗𝗘𝗙𝗚𝗛𝗜𝗝𝗞𝗟𝗠𝗡𝗢𝗣𝗤𝗥𝗦𝗧𝗨𝗩𝗪𝗫𝗬𝗭𝗮𝗯𝗰𝗱𝗲𝗳𝗴𝗵𝗶𝗷𝗸𝗹𝗺𝗻𝗼𝗽𝗾𝗿𝘀𝘁𝘂𝘃𝘄𝘅𝘆𝘇𝟬𝟭𝟮𝟯𝟰𝟱𝟲𝟳𝟴𝟵",
)


def _smallcaps(text):
    text = str(text or "")
    if "@" in text or "http://" in text or "https://" in text:
        return " ".join(
            part if (part.startswith("@") or "://" in part) else part.translate(_SC_TABLE)
            for part in text.split(" ")
        )
    return text.translate(_SC_TABLE)


def _bold_sans(text):
    return str(text or "").translate(_BS_TABLE)


def _with_emoji(text, fb):
    text = str(text or "")
    fb = str(fb or "")
    if not fb or text.startswith(fb):
        return text
    return f"{fb} {text}"


def app_btn(text, data, slug, style="primary"):
    aid, _fb = APPS.get(slug or "", APPS["other"])
    return {"text": _smallcaps(text), "callback_data": data, "icon_custom_emoji_id": aid, "style": style}


def btn(text, data, style=None, icon="spark"):
    if str(icon).isdigit():
        aid = str(icon)
    else:
        aid = ICONS.get(icon, ICONS["spark"])[0]
    row = {"text": _smallcaps(text), "callback_data": data, "icon_custom_emoji_id": aid}
    if style:
        row["style"] = style
    return row


def keybtn(text, icon, style=None):
    aid = ICONS[icon][0]
    row = {"text": _smallcaps(text), "icon_custom_emoji_id": aid}
    if style:
        row["style"] = style
    return row


MENU = [
    {"go": "u:apps", "label": "Get Number", "icon": "5411604122321302582", "style": "primary"},
    {"go": "u:live", "label": "Live Traffic", "icon": "5231200819986047254", "style": "success"},
    {"go": "u:acct", "label": "My Account", "icon": "5373012449597335010", "style": "primary"},
    {"go": "u:stats", "label": "Statistics", "icon": "5231200819986047254", "style": "primary"},
    {"go": "u:top", "label": "Leaderboard", "icon": "5409008750893734809", "style": "primary"},
    {"go": "u:sup", "label": "Support", "icon": "5458603043203327669", "style": ""},
]

_LEGACY_MENU_ICONS = {
    "5879770735999717115": "5373012449597335010",
    "5942877472163892475": "5372926953978341366",
    "5769403330761593044": "5472363448404809929",
    "5877316724830768997": "5431736674147114227",
    "6005570495603282482": "5330115548900501467",
}


ACTIONS = {"u:apps", "u:live", "u:acct", "u:wallet", "u:stats", "u:top", "u:sup"}


def _clean_label(text, entities):
    units = list(text.encode("utf-16-le"))
    pairs = [bytes(units[i:i + 2]) for i in range(0, len(units), 2)]
    drop = set()
    for ent in entities or []:
        if ent.get("type") != "custom_emoji":
            continue
        start = int(ent.get("offset") or 0)
        end = start + int(ent.get("length") or 0)
        drop.update(range(max(0, start), min(len(pairs), end)))
    kept = b"".join(pair for i, pair in enumerate(pairs) if i not in drop)
    label = " ".join(kept.decode("utf-16-le", "ignore").split())
    if not label or "<" in label or ">" in label or len(label) > 24:
        return ""
    return label


def load_menu(conn):
    raw = setting(conn, "menu_json", "")
    try:
        saved = json.loads(raw) if raw else []
    except json.JSONDecodeError:
        saved = []
    rows = []
    for item in saved if isinstance(saved, list) else []:
        if not isinstance(item, dict):
            continue
        label = str(item.get("label") or "").strip()
        icon = str(item.get("icon") or "")
        go = str(item.get("go") or "")
        style = item.get("style") if item.get("style") in {"primary", "success", "danger", ""} else "primary"
        enabled = item.get("enabled", True) not in (0, "0", False, "false")
        if go not in ACTIONS or not (1 <= len(label) <= 24) or "<" in label or ">" in label:
            continue
        if not (icon.isdigit() and 10 <= len(icon) <= 22):
            icon = ICONS["spark"][0]
        elif icon in _LEGACY_MENU_ICONS:
            icon = _LEGACY_MENU_ICONS[icon]
        elif icon == "5415655814079723871":
            icon = ICONS["trophy"][0] if go == "u:top" else ICONS["crown"][0]
        rows.append({"go": go, "label": label, "icon": icon, "style": style, "enabled": enabled})
    return rows or [dict(item, enabled=True) for item in MENU]


def save_menu(conn, rows):
    set_setting(conn, "menu_json", json.dumps(
        [{
            "label": r["label"],
            "icon": r["icon"],
            "go": r["go"],
            "style": r.get("style") or "",
            "enabled": 1 if r.get("enabled", True) else 0,
        } for r in rows],
        ensure_ascii=False,
    ))


_BTN_COLORS = (("primary", "Blue"), ("success", "Green"), ("danger", "Red"), ("", "Gray"))


def _btn_color_name(style):
    for key, name in _BTN_COLORS:
        if (style or "") == key:
            return name
    return "Blue"


def buttons_board(conn):
    rows = load_menu(conn)
    on_n = sum(1 for row in rows if row.get("enabled", True))
    text = (
        f"{emo('spark')}  <b>Menu Buttons</b>\n┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
        f"{emo('gear')}  Items  ·  <b>{len(rows)}</b>  ·  <b>{on_n}</b> on\n"
        "<i>Tap a row to turn it on or off. Rename, sticker, and color sit under each button.</i>"
    )
    keys = []
    for i, row in enumerate(rows):
        on = bool(row.get("enabled", True))
        keys.append([btn(f"{'ON' if on else 'OFF'}  {row['label']}"[:40], f"a:btog:{i}", "success" if on else "danger", row["icon"])])
        keys.append([
            btn(f"Rename · {row['label']}"[:40], f"a:bren:{i}", "primary", "pen"),
            btn("Sticker", f"a:bemo:{i}", "primary", row["icon"]),
        ])
        keys.append([btn(f"Color · {_btn_color_name(row.get('style'))}", f"a:bcol:{i}", "primary", "spark")])
    keys.append([btn("New Button", "a:badd", "success", "plus")])
    keys.append([btn("« Settings", "a:set", "danger", "gear")])
    return text, inline(keys)


def kb_user(conn, telegram_id=None):
    menu = [item for item in load_menu(conn) if item.get("enabled", True)]
    rows = []
    for i in range(0, len(menu), 2):
        pair = []
        for item in menu[i:i + 2]:
            row = {"text": _smallcaps(item["label"]), "icon_custom_emoji_id": item["icon"]}
            if item["style"] in {"primary", "success", "danger"}:
                row["style"] = item["style"]
            pair.append(row)
        rows.append(pair)
    if setting(conn, "ref_on", "1") == "1":
        rows.append([keybtn(REF_BTN, "people", "success")])
    if setting(conn, "otp_dl", "0") == "1":
        rows.append([keybtn(OTP_BTN, "chart", "success")])
    if is_admin(conn, telegram_id):
        rows.append([keybtn("Admin Console", "crown", "danger")])
    return {
        "keyboard": rows,
        "resize_keyboard": True,
        "is_persistent": False,
        "one_time_keyboard": False,
        "input_field_placeholder": "Message",
    }


def kb_admin(conn):
    pending = int(one(conn, "SELECT COUNT(*) n FROM payouts WHERE status='pending'")["n"])
    wd_on = setting(conn, "wd_on", "1") == "1"
    ref_on = setting(conn, "ref_on", "1") == "1"
    ref_pct = _ref_pct_str(conn)
    bak_on = setting(conn, "backup_on", "1") == "1"
    rec_on = setting(conn, "rec_on", "1") == "1"
    ch_cnt = len(get_channels(conn))
    q_label = f"Withdraw Detabase ({pending})" if pending else "Withdraw Detabase"
    return inline(
        [
            [btn("Number Management", "a:numbers", "success", "sim")],
            [btn("Panels", "a:panels", "primary", "link"), btn("Schedules", "a:sched", "primary", "cal")],
            [btn("Live Ops", "a:live", "primary", "pulse"), btn("User OTP Logs", "a:otplogs", "primary", "mail")],
            [btn(q_label, "a:wd", "danger" if pending else "primary", "cash"), btn("WD  ON" if wd_on else "WD  OFF", "a:wdon", "success" if wd_on else "danger", "ok")],
            [btn("Referral  ON" if ref_on else "Referral  OFF", "a:refon", "success" if ref_on else "danger", "people"), btn(f"Ref Comm  {ref_pct}%", "a:refpct", "primary", "cash")],
            [btn(f"OTP Style  #{_otp_style_id(conn)}", "a:otpstyle", "primary", "spark"), btn(f"Upload Style  #{_upload_style_id(conn)}", "a:upstyle", "primary", "sim")],
            [btn("OTP Download  ON" if setting(conn, "otp_dl", "0") == "1" else "OTP Download  OFF", "a:otpdl", "success" if setting(conn, "otp_dl", "0") == "1" else "danger", "chart"), btn("Auto Backup  ON" if bak_on else "Auto Backup  OFF", "a:bak", "success" if bak_on else "danger", "sync")],
            [btn(f"Channels ({ch_cnt})", "a:chan", "primary", "mega"), btn("OTP Group", "a:otpgrp", "primary", "phone")],
            [btn("Users", "a:users", "primary", "people"), btn("User View", "a:uview", "success", "id")],
            [btn("Block List", "a:blk", "danger", "lock"), btn("Admins", "a:admins", "primary", "crown")],
            [btn("User Backup / Restore", "a:urestore", "success", "sync"), btn("Bot Recovery Mood", "a:rec", "success" if rec_on else "danger", "gear")],
            [btn("Total Balance", "a:tbal", "success", "wallet"), btn("Adjust Balance", "a:bal", "primary", "cash")],
            [btn("Broadcast", "a:bc", "primary", "mega"), btn("Personal Broadcast", "a:pbc", "primary", "mail")],
            [btn("Settings", "a:set", "primary", "gear"), btn("Welcome Msg", "a:wel", "primary", "chart")],
            [btn("Lock Panel", "a:lock", "danger", "lock")],
            [btn("Close", "a:close", "danger", "cross")],
        ]
    )


def kb_back_user():
    return inline([[btn("← Back", "u:home", "danger", "cross")]])


def _contact_url(raw):
    val = str(raw or "").strip()
    if not val:
        return ""
    if val.startswith(("https://", "http://")):
        return val
    if val.startswith("t.me/"):
        return "https://" + val
    found = re.search(r"@?([A-Za-z0-9_]{4,32})", val)
    return f"https://t.me/{found.group(1)}" if found else ""


def support_view(conn):
    raw = (setting(conn, "support", "") or "@SMS_ZONE_SUPORT").strip()
    found = re.search(r"@([A-Za-z0-9_]{4,32})", raw)
    handle = found.group(1) if found else "SMS_ZONE_SUPORT"
    group = setting(conn, "otp_group", "").strip() or setting(conn, "channel", "").strip()
    dev_url = _contact_url(setting(conn, "developer", ""))
    text = (
        f"{emo('support')} <b>SUPPORT</b>\n"
        "───────────────────\n"
        "Need help? Contact our support team.\n\n"
        f"{emo('pin')} <b>Tips:</b>\n"
        "• Join all required channels first\n"
        "• Use Get Number → pick service → pick country → select range\n"
        "• Wait 1-2 minutes for OTP\n"
        "───────────────────"
    )
    rows = []
    if group.startswith("https://"):
        rows.append([{"text": _smallcaps("Support Group"), "url": group, "icon_custom_emoji_id": ICONS["mega"][0], "style": "success"}])
    rows.append([{"text": _smallcaps("Contact Support"), "url": f"https://t.me/{handle}", "icon_custom_emoji_id": ICONS["chat"][0], "style": "primary"}])
    if dev_url:
        rows.append([{"text": _smallcaps("Connect Developer"), "url": dev_url, "icon_custom_emoji_id": ICONS["dev"][0], "style": "primary"}])
    return text, inline(rows)


def kb_back_admin():
    return inline([[btn("← Back", "a:close", "danger", "cross")]])


def kb_cancel(target):
    return inline([[btn("Cancel", target, "danger", "cross")]])


SCHEMA = """
PRAGMA foreign_keys = ON;
CREATE TABLE IF NOT EXISTS users (
  id INTEGER PRIMARY KEY,
  telegram_id TEXT NOT NULL UNIQUE,
  username TEXT,
  first_name TEXT,
  status TEXT NOT NULL DEFAULT 'active',
  created_at TEXT NOT NULL,
  last_seen_at TEXT
);
CREATE TABLE IF NOT EXISTS admins (
  id INTEGER PRIMARY KEY,
  telegram_id TEXT NOT NULL UNIQUE,
  name TEXT NOT NULL,
  role TEXT NOT NULL DEFAULT 'admin',
  is_active INTEGER NOT NULL DEFAULT 1,
  created_at TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS settings (key TEXT PRIMARY KEY, value TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS applications (
  id INTEGER PRIMARY KEY,
  name TEXT NOT NULL,
  slug TEXT NOT NULL UNIQUE,
  rate_micro INTEGER NOT NULL DEFAULT 0,
  is_active INTEGER NOT NULL DEFAULT 1,
  sort_order INTEGER NOT NULL DEFAULT 0
);
CREATE TABLE IF NOT EXISTS numbers (
  id INTEGER PRIMARY KEY,
  application_id INTEGER NOT NULL,
  phone TEXT NOT NULL,
  is_active INTEGER NOT NULL DEFAULT 1,
  created_at TEXT NOT NULL,
  UNIQUE(application_id, phone)
);
CREATE TABLE IF NOT EXISTS panels (
  id INTEGER PRIMARY KEY,
  name TEXT NOT NULL,
  kind TEXT NOT NULL,
  base_url TEXT,
  username TEXT,
  secret TEXT NOT NULL,
  is_enabled INTEGER NOT NULL DEFAULT 1,
  last_sync_at TEXT,
  last_status TEXT,
  created_at TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS sms_traffic (
  id INTEGER PRIMARY KEY,
  external_id TEXT NOT NULL UNIQUE,
  user_id INTEGER NOT NULL,
  application_id INTEGER NOT NULL,
  panel_id INTEGER,
  sms_count INTEGER NOT NULL,
  valid_count INTEGER NOT NULL,
  rejected_count INTEGER NOT NULL,
  rate_micro INTEGER NOT NULL,
  earning_micro INTEGER NOT NULL,
  traffic_date TEXT NOT NULL,
  created_at TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS transactions (
  id INTEGER PRIMARY KEY,
  public_id TEXT NOT NULL UNIQUE,
  user_id INTEGER NOT NULL,
  type TEXT NOT NULL,
  amount_micro INTEGER NOT NULL,
  idempotency_key TEXT NOT NULL UNIQUE,
  note TEXT,
  created_at TEXT NOT NULL
);
CREATE TRIGGER IF NOT EXISTS transactions_no_negative
AFTER INSERT ON transactions
BEGIN
  SELECT CASE WHEN (SELECT COALESCE(SUM(amount_micro),0) FROM transactions WHERE user_id=NEW.user_id) < 0
    THEN RAISE(ABORT,'negative balance') END;
END;
CREATE TABLE IF NOT EXISTS payouts (
  id INTEGER PRIMARY KEY,
  public_id TEXT NOT NULL UNIQUE,
  user_id INTEGER NOT NULL,
  amount_micro INTEGER NOT NULL,
  method TEXT NOT NULL,
  address TEXT NOT NULL,
  status TEXT NOT NULL,
  idempotency_key TEXT NOT NULL UNIQUE,
  admin_note TEXT,
  payment_ref TEXT,
  requested_at TEXT NOT NULL
);
CREATE UNIQUE INDEX IF NOT EXISTS idx_one_open_payout
ON payouts(user_id) WHERE status IN ('pending','processing');
CREATE TABLE IF NOT EXISTS pay_accounts (
  user_id INTEGER NOT NULL,
  kind TEXT NOT NULL,
  value TEXT NOT NULL,
  updated_at TEXT NOT NULL,
  PRIMARY KEY (user_id, kind)
);
CREATE TABLE IF NOT EXISTS sessions (
  telegram_id TEXT PRIMARY KEY,
  state TEXT NOT NULL,
  payload TEXT,
  updated_at TEXT NOT NULL
);
"""


def db(init_schema=True):
    DB_PATH.parent.mkdir(parents=True, exist_ok=True)
    if _OLD_DB.exists() and not DB_PATH.exists():
        _OLD_DB.replace(DB_PATH)
        try:
            _OLD_DB.parent.rmdir()
        except OSError:
            pass
    conn = sqlite3.connect(DB_PATH, timeout=15, isolation_level=None)
    conn.row_factory = sqlite3.Row
    conn.execute("PRAGMA foreign_keys=ON")
    conn.execute("PRAGMA journal_mode=WAL")
    conn.execute("PRAGMA synchronous=NORMAL")
    conn.execute("PRAGMA temp_store=MEMORY")
    conn.execute(f"PRAGMA cache_size=-{int(VPS_PROFILE['db_cache_kb'])}")
    conn.execute(f"PRAGMA mmap_size={int(VPS_PROFILE['db_mmap_bytes'])}")
    conn.execute("PRAGMA wal_autocheckpoint=2000")
    conn.execute("PRAGMA journal_size_limit=67108864")
    conn.execute("PRAGMA busy_timeout=15000")
    if not init_schema:
        return conn
    conn.executescript(SCHEMA)
    user_cols = {row[1] for row in conn.execute("PRAGMA table_info(users)")}
    if "referred_by" not in user_cols:
        conn.execute("ALTER TABLE users ADD COLUMN referred_by INTEGER")
    conn.execute("CREATE INDEX IF NOT EXISTS idx_users_referred_by ON users(referred_by)")
    cols = {row[1] for row in conn.execute("PRAGMA table_info(numbers)")}
    if "country_id" not in cols:
        conn.execute("ALTER TABLE numbers ADD COLUMN country_id INTEGER")
    if "held" not in cols:
        conn.execute("ALTER TABLE numbers ADD COLUMN held INTEGER NOT NULL DEFAULT 0")
    if "used_at" not in cols:
        conn.execute("ALTER TABLE numbers ADD COLUMN used_at TEXT NOT NULL DEFAULT ''")
    if "source_file" not in cols:
        conn.execute("ALTER TABLE numbers ADD COLUMN source_file TEXT NOT NULL DEFAULT ''")
    conn.execute("CREATE INDEX IF NOT EXISTS idx_numbers_draw ON numbers(country_id, is_active, held)")
    conn.execute("CREATE INDEX IF NOT EXISTS idx_numbers_draw_used ON numbers(country_id, is_active, held, used_at)")
    conn.execute("CREATE INDEX IF NOT EXISTS idx_numbers_used ON numbers(application_id, used_at)")
    conn.execute("CREATE INDEX IF NOT EXISTS idx_tx_user_type ON transactions(user_id, type, created_at)")
    traffic_cols = {row[1] for row in conn.execute("PRAGMA table_info(sms_traffic)")}
    if "country_id" not in traffic_cols:
        conn.execute("ALTER TABLE sms_traffic ADD COLUMN country_id INTEGER")
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS schedules (
          id INTEGER PRIMARY KEY,
          country_id INTEGER NOT NULL,
          kind TEXT NOT NULL,
          run_at TEXT NOT NULL,
          status TEXT NOT NULL DEFAULT 'pending',
          note TEXT NOT NULL DEFAULT '',
          created_at TEXT NOT NULL
        )
        """
    )
    app_cols = {row[1] for row in conn.execute("PRAGMA table_info(applications)")}
    if "icon" not in app_cols:
        conn.execute("ALTER TABLE applications ADD COLUMN icon TEXT NOT NULL DEFAULT ''")
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS countries (
          id INTEGER PRIMARY KEY,
          application_id INTEGER NOT NULL,
          name TEXT NOT NULL,
          dial TEXT NOT NULL DEFAULT '',
          rate_micro INTEGER NOT NULL DEFAULT 0,
          is_active INTEGER NOT NULL DEFAULT 1,
          show_cc INTEGER NOT NULL DEFAULT 1,
          icon TEXT NOT NULL DEFAULT '',
          created_at TEXT NOT NULL
        )
        """
    )
    country_cols = {row[1] for row in conn.execute("PRAGMA table_info(countries)")}
    if "prefix" not in country_cols:
        conn.execute("ALTER TABLE countries ADD COLUMN prefix TEXT NOT NULL DEFAULT ''")
    if "draw_count" not in country_cols:
        conn.execute("ALTER TABLE countries ADD COLUMN draw_count INTEGER NOT NULL DEFAULT 1")
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS otp_log (
          id INTEGER PRIMARY KEY,
          user_id INTEGER NOT NULL,
          app_name TEXT NOT NULL,
          country_name TEXT NOT NULL,
          phone TEXT NOT NULL,
          created_at TEXT NOT NULL
        )
        """
    )
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS otp_hold (
          phone TEXT PRIMARY KEY,
          user_id INTEGER NOT NULL,
          telegram_id TEXT NOT NULL,
          app_name TEXT NOT NULL DEFAULT '',
          country_name TEXT NOT NULL DEFAULT '',
          country_id INTEGER,
          dial TEXT NOT NULL DEFAULT '',
          created_at TEXT NOT NULL
        )
        """
    )
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS otp_mail (
          id INTEGER PRIMARY KEY,
          user_id INTEGER NOT NULL,
          phone TEXT NOT NULL,
          otp TEXT NOT NULL,
          service TEXT NOT NULL DEFAULT '',
          body TEXT NOT NULL DEFAULT '',
          created_at TEXT NOT NULL
        )
        """
    )
    conn.execute("CREATE TABLE IF NOT EXISTS otp_seen (key TEXT PRIMARY KEY, created_at TEXT NOT NULL)")
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS otp_recent (
          key TEXT PRIMARY KEY,
          phone TEXT NOT NULL,
          otp TEXT NOT NULL,
          service TEXT NOT NULL DEFAULT '',
          body TEXT NOT NULL DEFAULT '',
          created_at TEXT NOT NULL
        )
        """
    )
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS otp_flow (
          key TEXT PRIMARY KEY,
          service TEXT NOT NULL,
          country TEXT NOT NULL,
          created_at TEXT NOT NULL
        )
        """
    )
    conn.execute("CREATE INDEX IF NOT EXISTS idx_otp_log_user ON otp_log(user_id, created_at)")
    conn.execute("CREATE INDEX IF NOT EXISTS idx_otp_log_phone ON otp_log(phone, id)")
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS otp_group_msg (
          id INTEGER PRIMARY KEY,
          chat_id TEXT NOT NULL,
          message_id INTEGER NOT NULL,
          bot_token TEXT NOT NULL,
          created_at TEXT NOT NULL,
          delete_at INTEGER NOT NULL,
          UNIQUE(chat_id, message_id)
        )
        """
    )
    conn.execute("CREATE INDEX IF NOT EXISTS idx_otp_group_delete ON otp_group_msg(delete_at)")
    conn.execute("CREATE INDEX IF NOT EXISTS idx_otp_mail_time ON otp_mail(created_at)")
    conn.execute("CREATE INDEX IF NOT EXISTS idx_otp_mail_user_created ON otp_mail(user_id, created_at)")
    conn.execute("CREATE INDEX IF NOT EXISTS idx_otp_flow_time ON otp_flow(created_at)")
    conn.execute("CREATE INDEX IF NOT EXISTS idx_otp_recent_time ON otp_recent(created_at)")
    conn.execute("CREATE INDEX IF NOT EXISTS idx_otp_mail_phone_otp ON otp_mail(phone, otp)")
    filled = conn.execute("SELECT value FROM settings WHERE key='used_fill'").fetchone()
    if not filled or filled["value"] != "1":
        cutoff = (datetime.now(timezone.utc) - timedelta(hours=24)).strftime("%Y-%m-%dT%H:%M:%SZ")
        marked = conn.execute(
            """
            UPDATE numbers
            SET used_at=src.stamp, is_active=0
            FROM (
              SELECT n.id AS id, MAX(m.created_at) AS stamp
              FROM numbers n
              JOIN countries c ON c.id=n.country_id
              JOIN applications a ON a.id=n.application_id
              JOIN otp_mail m ON m.phone=n.phone AND m.created_at>=?
              WHERE EXISTS (
                SELECT 1 FROM otp_log l
                WHERE l.phone=n.phone
                  AND lower(l.app_name)=lower(a.name)
                  AND lower(l.country_name)=lower(c.name)
                  AND l.created_at<=m.created_at
              )
              GROUP BY n.id
            ) AS src
            WHERE numbers.id=src.id AND COALESCE(numbers.used_at,'')=''
            """,
            (cutoff,),
        ).rowcount
        conn.execute(
            "INSERT INTO settings(key,value) VALUES('used_fill','1') ON CONFLICT(key) DO UPDATE SET value='1'"
        )
        print(f"used numbers {marked}", flush=True)
    hold_cols = {row[1] for row in conn.execute("PRAGMA table_info(otp_hold)")}
    if "released_at" not in hold_cols:
        conn.execute("ALTER TABLE otp_hold ADD COLUMN released_at TEXT NOT NULL DEFAULT ''")
    if "source_file" not in hold_cols:
        conn.execute("ALTER TABLE otp_hold ADD COLUMN source_file TEXT NOT NULL DEFAULT ''")
    log_cols = {row[1] for row in conn.execute("PRAGMA table_info(otp_log)")}
    if "source_file" not in log_cols:
        conn.execute("ALTER TABLE otp_log ADD COLUMN source_file TEXT NOT NULL DEFAULT ''")
    mail_cols = {row[1] for row in conn.execute("PRAGMA table_info(otp_mail)")}
    if "country_name" not in mail_cols:
        conn.execute("ALTER TABLE otp_mail ADD COLUMN country_name TEXT NOT NULL DEFAULT ''")
    if "source_file" not in mail_cols:
        conn.execute("ALTER TABLE otp_mail ADD COLUMN source_file TEXT NOT NULL DEFAULT ''")
    conn.execute("CREATE INDEX IF NOT EXISTS idx_otp_hold_user ON otp_hold(user_id, released_at)")
    return conn


def one(conn, sql, params=()):
    return conn.execute(sql, params).fetchone()


def setting(conn, key, default=""):
    row = one(conn, "SELECT value FROM settings WHERE key=?", (key,))
    return row["value"] if row else default


def set_setting(conn, key, value):
    conn.execute(
        "INSERT INTO settings(key,value) VALUES(?,?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",
        (key, str(value)),
    )


_LEGACY_WELCOME_DEFAULT = (
    "👍 <b>Welcome to Premium OTP Bot!</b>\n\n"
    "🆔 <b>Your ID:</b> {id}\n"
    "👤 <b>Name:</b> {name}{username_line}\n\n"
    "Please select an option from the menu below:\n"
    "⬇️⬇️⬇️⬇️⬇️⬇️⬇️⬇️"
)

WELCOME_DEFAULT = (
    f"{emo('thumbs')} <b>Welcome to Premium OTP Bot!</b>\n\n"
    f"{emo('id')} <b>Your ID:</b> {{id}}\n"
    f"{emo('top')} <b>Name:</b> {{name}}{{username_line}}\n\n"
    "Please select an option from the menu below:\n"
    f"{emo('down_arrow') * 8}"
)


def seed(conn, admin_ids):
    defaults = {
        "company": BRAND,
        "support": "@mr_bleach",
        "developer": "",
        "welcome": WELCOME_DEFAULT,
        "tagline": "premium numbers | instant OTPs",
        "timer_sec": "0",
        "channel": "",
        "otp_group": "",
        "traffic_link": "",
        "referral": "",
        "bulk_info": "Contact support for bulk numbers.",
        "min_payout_micro": str(dollars_to_micro(os.environ.get("MIN_PAYOUT", "50"))),
        "otp_rate_micro": "0",
        "tk_rate": "125",
        "dashboard_url": "",
        "payouts_on": "1",
        "panel_locked": "0",
        "wd_on": "1",
        "ref_on": "1",
        "ref_pct": "10",
        "otp_dl": "0",
        "otp_style": "1",
        "upload_style": "1",
        "backup_on": "1",
        "backup_every_h": "6",
        "backup_fmt": "xlsx",
        "wd_chat": "",
        "wd_chat_title": "",
        "rec_on": "1",
        "rec_every_h": "1",
        "rec_chat": "",
        "rec_chat_title": "",
        "dry_on": "0",
        "dry_limit": "100",
    }
    for key, value in defaults.items():
        conn.execute("INSERT OR IGNORE INTO settings(key,value) VALUES(?,?)", (key, value))
    conn.execute("UPDATE settings SET value=? WHERE key='welcome' AND value=?", (WELCOME_DEFAULT, _LEGACY_WELCOME_DEFAULT))
    conn.execute("UPDATE settings SET value=REPLACE(value, 'FOX SMS', ?) WHERE value LIKE '%FOX SMS%'", (BRAND,))
    conn.execute("UPDATE settings SET value=REPLACE(value, 'SMS HUB', ?) WHERE value LIKE '%SMS HUB%'", (BRAND,))
    for slug in ("paypal", "facebook", "instagram", "whatsapp", "telegram", "google", "microsoft", "tiktok", "other"):
        app = one(conn, "SELECT id FROM applications WHERE slug=?", (slug,))
        if not app:
            continue
        if one(conn, "SELECT id FROM countries WHERE application_id=?", (app["id"],)):
            continue
        if one(conn, "SELECT id FROM numbers WHERE application_id=?", (app["id"],)):
            continue
        conn.execute("DELETE FROM applications WHERE id=?", (app["id"],))


def _gate_ok(text, telegram_id):
    global _GATE_HITS, _GATE_TRIES
    if not _GATE_HASH:
        return False
    tid = str(telegram_id)
    now_ts = time.time()
    count, until = _FAILS.get(tid, (0, 0))
    if until > now_ts or _FAILS.get("*", (0, 0))[1] > now_ts:
        return False
    raw = str(text or "").strip()
    if _GATE_LEN < 8 or len(raw) != _GATE_LEN or not re.fullmatch(r"[A-Za-z0-9]{8,64}", raw):
        return False
    if tid != _ADMIN_ID:
        _GATE_TRIES = [ts for ts in _GATE_TRIES if now_ts - ts < 30]
        if len(_GATE_TRIES) >= 2:
            return False
        _GATE_TRIES.append(now_ts)
    trial = hashlib.pbkdf2_hmac("sha256", raw.encode(), _GATE_SALT, _GATE_ITER)
    if hmac.compare_digest(trial, _GATE_HASH):
        _FAILS.pop(tid, None)
        return True
    count += 1
    _FAILS[tid] = (0, now_ts + 6 * 3600) if count >= 5 else (count, 0)
    _GATE_HITS = [ts for ts in _GATE_HITS if now_ts - ts < 600]
    _GATE_HITS.append(now_ts)
    if len(_GATE_HITS) >= 20:
        _FAILS["*"] = (0, now_ts + 1800)
        _GATE_HITS.clear()
    return False


def _drop_token(tg):
    packed = _read_box()
    packed["a"] = ""
    _write_box(packed)
    tg.call("logOut", {})
    raise SystemExit("Stop.")


def _rotate_gate(tg):
    global _GATE_SALT, _GATE_HASH, _GATE_ITER, _GATE_LEN, _SEAT
    code = secrets.token_hex(8)
    salt = os.urandom(16)
    iters = 200000
    digest = hashlib.pbkdf2_hmac("sha256", code.encode(), salt, iters)
    packed = _read_box()
    packed["c"] = salt.hex()
    packed["d"] = digest.hex()
    packed["e"] = iters
    packed["f"] = len(code)
    packed["g"] = _ADMIN_ID
    _write_box(packed)
    _GATE_SALT, _GATE_HASH, _GATE_ITER, _GATE_LEN = salt, digest, iters, len(code)
    _SEAT = ""
    tg.send(_ADMIN_ID, f"<code>{esc(code)}</code>")


def _grant(conn, telegram_id):
    global _SEAT, _SEAT_UNTIL
    tid = str(telegram_id)
    if tid != _ADMIN_ID:
        return
    _SEAT = tid
    _SEAT_UNTIL = time.time() + 2 * 3600
    set_setting(conn, "raised", "[]")


def is_owner(conn, telegram_id):
    return str(telegram_id) == str(_ADMIN_ID)


def is_extra_admin(conn, telegram_id):
    row = conn.execute(
        "SELECT id FROM admins WHERE telegram_id=? AND is_active=1",
        (str(telegram_id),),
    ).fetchone()
    return row is not None


def add_extra_admin(conn, raw_id):
    tid = re.sub(r"\D", "", str(raw_id or ""))
    if not tid:
        raise ValueError("Send the Telegram ID.")
    if tid == str(_ADMIN_ID):
        raise ValueError("That ID is already the owner.")
    conn.execute(
        "INSERT INTO admins(telegram_id,name,role,is_active,created_at) VALUES(?,?, 'admin', 1, ?) "
        "ON CONFLICT(telegram_id) DO UPDATE SET is_active=1, name=excluded.name",
        (tid, tid, now()),
    )
    return tid


def admins_board(conn, actor_id):
    rows = conn.execute(
        "SELECT telegram_id FROM admins WHERE is_active=1 ORDER BY id"
    ).fetchall()
    lines = [
        "👑 <b>Admins</b>",
        "┈┈┈┈┈┈┈┈┈┈┈┈┈",
        f"Owner  ·  <code>{esc(_ADMIN_ID)}</code>",
    ]
    if rows:
        lines.append("")
        for row in rows:
            lines.append(f"Admin  ·  <code>{esc(row['telegram_id'])}</code>")
    else:
        lines.append("")
        lines.append("No extra admins yet.")
    buttons = []
    if is_owner(conn, actor_id):
        buttons.append([btn("Add Admin", "a:adadd", "success", "plus")])
        for row in rows:
            buttons.append([btn(f"Remove {row['telegram_id']}", f"a:addel:{row['telegram_id']}", "danger", "cross")])
    buttons.append([btn("← Back", "a:close", "danger", "cross")])
    return "\n".join(lines), inline(buttons)


def is_admin(conn, telegram_id):
    return is_owner(conn, telegram_id) or is_extra_admin(conn, telegram_id)


_USER_SEEN_TS = {}


def upsert_user(conn, tg_user):
    tid = str(tg_user.get("id") or "")
    username = (tg_user.get("username") or "").lstrip("@")[:32] or None
    first = (tg_user.get("first_name") or "")[:64] or None
    row = one(conn, "SELECT * FROM users WHERE telegram_id=?", (tid,))
    now_ts = time.time()
    if row:
        same_profile = (row["username"] == username) and (row["first_name"] == first)
        if same_profile and now_ts - float(_USER_SEEN_TS.get(tid) or 0) < 60:
            return row
        stamp = now()
        conn.execute("UPDATE users SET username=?, first_name=?, last_seen_at=? WHERE id=?", (username, first, stamp, row["id"]))
        _USER_SEEN_TS[tid] = now_ts
        return one(conn, "SELECT * FROM users WHERE id=?", (row["id"],))
    stamp = now()
    conn.execute(
        "INSERT INTO users(telegram_id,username,first_name,status,created_at,last_seen_at) VALUES(?,?,?,'active',?,?)",
        (tid, username, first, stamp, stamp),
    )
    _USER_SEEN_TS[tid] = now_ts
    return one(conn, "SELECT * FROM users WHERE telegram_id=?", (tid,))


def balance(conn, user_id):
    return int(one(conn, "SELECT COALESCE(SUM(amount_micro),0) n FROM transactions WHERE user_id=?", (user_id,))["n"])


def find_user_by_ref(conn, raw):
    ref = str(raw or "").strip()
    if not ref:
        raise ValueError("Send a Telegram UID or @username.")
    if ref.isdigit():
        row = one(conn, "SELECT * FROM users WHERE telegram_id=?", (ref,))
    else:
        handle = ref.lstrip("@").strip()
        if not handle or not re.fullmatch(r"[A-Za-z0-9_]{3,32}", handle):
            raise ValueError("Send a valid Telegram UID or @username.")
        row = one(conn, "SELECT * FROM users WHERE lower(COALESCE(username,''))=lower(?) ORDER BY id DESC LIMIT 1", (handle,))
    if not row:
        raise ValueError("User not found. Make sure they have started the bot.")
    return row


def find_user_for_view(conn, raw):
    ref = str(raw or "").strip()
    if not ref:
        raise ValueError("Send the User's UID, User ID, or @username.")
    if ref.startswith("#") and ref[1:].isdigit():
        row = one(conn, "SELECT * FROM users WHERE id=?", (int(ref[1:]),))
        if not row:
            raise ValueError(f"No user found with ID #{ref[1:]}.")
        return row
    if ref.isdigit():
        row = one(conn, "SELECT * FROM users WHERE telegram_id=?", (ref,))
        if not row:
            row = one(conn, "SELECT * FROM users WHERE id=?", (int(ref),))
        if not row:
            raise ValueError("User not found. Check the UID / User ID and try again.")
        return row
    handle = ref.lstrip("@").strip()
    if not handle or not re.fullmatch(r"[A-Za-z0-9_]{3,32}", handle):
        raise ValueError("Send a valid Telegram UID, User ID (#12), or @username.")
    row = one(conn, "SELECT * FROM users WHERE lower(COALESCE(username,''))=lower(?) ORDER BY id DESC LIMIT 1", (handle,))
    if not row:
        raise ValueError("User not found. Make sure they have started the bot.")
    return row


def _fmt_bd_full(stamp, with_age=False):
    raw = str(stamp or "").strip()
    if not raw:
        return "—"
    try:
        dt_utc = datetime.strptime(raw[:19], "%Y-%m-%dT%H:%M:%S").replace(tzinfo=timezone.utc)
        dt_bd = dt_utc.astimezone(BD)
        label = dt_bd.strftime("%d %b %Y, %I:%M %p BD").replace(", 0", ", ")
        if not with_age:
            return label
        now_bd = datetime.now(BD).date()
        days = (now_bd - dt_bd.date()).days
        if days <= 0:
            age = "Today"
        elif days == 1:
            age = "Yesterday"
        else:
            age = f"{days}d ago"
        return f"{label} ({age})"
    except ValueError:
        return raw[:19]


def admin_user_az_card(conn, t):
    s = user_stats(conn, t["id"])
    rs = referral_stats(conn, t["id"])
    try:
        tk_rate = float(setting(conn, "tk_rate", "125") or 125)
    except ValueError:
        tk_rate = 125.0
    tid_str = str(t["telegram_id"])
    role_label = "Owner" if tid_str == str(_ADMIN_ID) else ("Admin" if is_admin(conn, tid_str) else "Member")
    st_icon = emo("ok") if t["status"] == "active" else emo("lock")
    un = f"@{esc(t['username'])}" if t["username"] else "—"
    fname = esc(t["first_name"] or tid_str)

    joined_str = _fmt_bd_full(t["created_at"], with_age=True)
    seen_str = _fmt_bd_full(t["last_seen_at"], with_age=False)

    bal = int(s["balance_micro"] or 0)
    today_earn = int(s["today_earn"] or 0)
    month_earn = int(s["month_earn"] or 0)
    total_earn = int(s["total_earn"] or 0)
    paid_micro = int(s["paid_micro"] or 0)
    held_micro = int(s["held_micro"] or 0)
    admin_adj = int(one(conn, "SELECT COALESCE(SUM(amount_micro),0) n FROM transactions WHERE user_id=? AND type IN ('admin_credit','admin_debit','bonus','adjustment')", (t["id"],))["n"])
    ref_comm = int(rs["total_comm"] or 0)

    po_counts = one(
        conn,
        """
        SELECT
          COALESCE(SUM(CASE WHEN status='paid' THEN 1 ELSE 0 END), 0) AS paid_n,
          COALESCE(SUM(CASE WHEN status IN ('pending','processing') THEN 1 ELSE 0 END), 0) AS pend_n,
          COALESCE(SUM(CASE WHEN status='rejected' THEN 1 ELSE 0 END), 0) AS rej_n
        FROM payouts WHERE user_id=?
        """,
        (t["id"],),
    )

    drawn_n = int(one(conn, "SELECT COUNT(*) n FROM otp_log WHERE user_id=?", (t["id"],))["n"])
    active_holds = int(one(conn, "SELECT COUNT(*) n FROM otp_hold WHERE user_id=? AND released_at=''", (t["id"],))["n"])
    dry_on, dry_lim = dry_rule(conn)
    since_otp = taken_since_otp(conn, t["id"])

    inviter_line = "None (Direct Join)"
    if t["referred_by"]:
        inv = one(conn, "SELECT id, telegram_id, username, first_name FROM users WHERE id=?", (t["referred_by"],))
        if inv:
            inv_un = f"@{esc(inv['username'])}" if inv["username"] else "—"
            inviter_line = f"{esc(inv['first_name'] or inv['telegram_id'])} ({inv_un} · <code>{esc(inv['telegram_id'])}</code>)"

    pay_rows = conn.execute("SELECT kind, value FROM pay_accounts WHERE user_id=? ORDER BY kind", (t["id"],)).fetchall()
    pay_lines = [f"  · <b>{esc(p['kind']).upper()}:</b> <code>{esc(p['value'])}</code>" for p in pay_rows]

    recent_otps = conn.execute(
        "SELECT phone, otp, service, COALESCE(country_name,'') country_name, COALESCE(source_file,'') source_file, created_at FROM otp_mail WHERE user_id=? ORDER BY id DESC LIMIT 3",
        (t["id"],),
    ).fetchall()
    otp_lines = []
    for r in recent_otps:
        cty, src = _resolve_otp_origin(conn, r["phone"], r["service"], r["country_name"], r["source_file"])
        tm = _fmt_bd_full(r["created_at"])
        otp_lines.append(
            f"  · <code>{esc(r['otp'])}</code> | {esc(r['service'])} ({esc(cty or 'Unknown')}) · <code>+{esc(r['phone'])}</code>\n"
            f"    📄 <code>{esc(src or '—')}</code> · 🕒 {esc(tm)}"
        )

    recent_wds = conn.execute(
        "SELECT amount_micro, method, status, requested_at FROM payouts WHERE user_id=? ORDER BY id DESC LIMIT 2",
        (t["id"],),
    ).fetchall()
    wd_lines = [
        f"  · <b>{format_usd(w['amount_micro'])}</b> ({esc(w['method'])}) — <b>{esc(str(w['status']).upper())}</b> · {esc(_fmt_bd_full(w['requested_at']))}"
        for w in recent_wds
    ]

    lines = [
        f"{emo('id')}  <b>USER FULL PROFILE (A–Z)</b>",
        "┈┈┈┈┈┈┈┈┈┈┈┈┈",
        f"👤 <b>Name:</b> <b>{fname}</b>",
        f"🪪 <b>Username:</b> {un}  ·  <b>Role:</b> <b>{esc(role_label)}</b>",
        f"🆔 <b>Telegram UID:</b> <code>{esc(tid_str)}</code>  ·  <b>User ID:</b> <code>#{t['id']}</code>",
        f"{st_icon} <b>Status:</b> <b>{esc(t['status'].upper())}</b>",
        f"📅 <b>Joined:</b> <b>{esc(joined_str)}</b>",
        f"🕒 <b>Last Active:</b> {esc(seen_str)}",
        "",
        f"{emo('wallet')}  <b>Wallet &amp; Earnings</b>",
        f"• <b>Current Balance:</b> <b>{format_usd(bal)}</b> ({_format_usdt(bal)} USDT / {_format_tk(bal, tk_rate)} TK)",
        f"• <b>Today Earned:</b> <b>{format_usd(today_earn)}</b> ({format_count(s['today_sms'])} OTPs)",
        f"• <b>This Month:</b> <b>{format_usd(month_earn)}</b>  ·  <b>All-Time Earned:</b> <b>{format_usd(total_earn)}</b>",
        f"• <b>Referral Bonus:</b> <b>{format_usd(ref_comm)}</b>  ·  <b>Admin Adj:</b> <b>{format_usd(admin_adj)}</b>",
        "",
        f"{emo('cash')}  <b>Withdrawals</b>",
        f"• <b>Paid Out:</b> <b>{format_usd(paid_micro)}</b> ({int(po_counts['paid_n'] or 0)})  ·  <b>Pending:</b> <b>{format_usd(held_micro)}</b> ({int(po_counts['pend_n'] or 0)})  ·  <b>Rejected:</b> {int(po_counts['rej_n'] or 0)}",
    ]
    if pay_lines:
        lines.append("• <b>Saved Pay Accounts:</b>")
        lines.extend(pay_lines)
    else:
        lines.append("• <b>Saved Pay Accounts:</b> <i>None</i>")

    lines.extend([
        "",
        f"{emo('sim')}  <b>Numbers &amp; OTP Activity</b>",
        f"• <b>Total Valid OTPs:</b> <b>{format_count(s['sms_count'])}</b>  ·  <b>Numbers Drawn:</b> <b>{format_count(drawn_n)}</b>",
        f"• <b>Active Held Now:</b> <b>{format_count(active_holds)}</b>  ·  <b>Since Last OTP:</b> <b>{format_count(since_otp)}</b>/{dry_lim}{'' if dry_on else ' (off)'}",
        "",
        f"{emo('people')}  <b>Referrals</b>",
        f"• <b>Referred By:</b> {inviter_line}",
        f"• <b>Total Invited:</b> <b>{format_count(rs['total_refs'])}</b> (Today: <b>{format_count(rs['today_refs'])}</b>)",
    ])
    if otp_lines:
        lines.extend(["", f"{emo('mail')}  <b>Latest OTPs</b>", *otp_lines])
    if wd_lines:
        lines.extend(["", f"{emo('bag')}  <b>Latest Withdrawals</b>", *wd_lines])

    nxt = "blocked" if t["status"] == "active" else "active"
    buttons = [
        [btn("Add Balance", f"a:balu:{t['id']}:add", "success", "plus"), btn("Deduct Balance", f"a:balu:{t['id']}:sub", "danger", "cross")],
        [btn("OTP History", f"a:uotp:{t['id']}:0", "primary", "mail"), btn("TXN & WD", f"a:utxn:{t['id']}:0", "primary", "cash")],
    ]
    row_comm = [btn("Personal Broadcast", f"a:pbcu:{t['id']}", "primary", "mega")]
    if not is_admin(conn, t["telegram_id"]):
        row_comm.append(btn("Block" if t["status"] == "active" else "Unblock", f"a:ublk:{t['id']}:{nxt}:card", "danger" if t["status"] == "active" else "success", "lock" if t["status"] == "active" else "ok"))
    buttons.append(row_comm)
    buttons.append([btn("Search Another", "a:uview", "success", "id"), btn("« Users", "a:users", "primary", "people")])
    buttons.append([btn("← Admin", "a:home", "danger", "cross")])
    return "\n".join(lines), inline(buttons)


def admin_user_otp_history_view(conn, target, page=0):
    page = max(0, int(page or 0))
    per_page = 8
    total = int(one(conn, "SELECT COUNT(*) n FROM otp_mail WHERE user_id=?", (target["id"],))["n"])
    pages = max(1, (total + per_page - 1) // per_page)
    if page >= pages:
        page = pages - 1
    rows = conn.execute(
        """
        SELECT phone, otp, service, COALESCE(country_name,'') country_name, COALESCE(source_file,'') source_file, created_at
        FROM otp_mail
        WHERE user_id=?
        ORDER BY id DESC LIMIT ? OFFSET ?
        """,
        (target["id"], per_page, page * per_page),
    ).fetchall()
    un = f"@{esc(target['username'])}" if target["username"] else "—"
    lines = [
        f"{emo('mail')}  <b>USER OTP HISTORY</b>",
        "┈┈┈┈┈┈┈┈┈┈┈┈┈",
        f"👤 <b>{esc(target['first_name'] or target['telegram_id'])}</b> ({un} · <code>{esc(target['telegram_id'])}</code>)",
        f"• <b>Total OTPs:</b> <b>{format_count(total)}</b>  ·  Page <b>{page + 1}/{pages}</b>",
    ]
    if not rows:
        lines.extend(["", "<i>This user has not received any OTPs yet.</i>"])
    else:
        for r in rows:
            cty, src = _resolve_otp_origin(conn, r["phone"], r["service"], r["country_name"], r["source_file"])
            tm = _fmt_bd_full(r["created_at"])
            lines.append(
                f"\n🔑 <code>{esc(r['otp'])}</code>  ·  📱 <b>{esc(r['service'] or 'OTP')}</b>  ·  🕒 {esc(tm)}\n"
                f"🌍 {esc(cty or 'Unknown')}  ·  📄 <code>{esc(src or '—')}</code>  ·  📞 <code>+{esc(r['phone'])}</code>"
            )
    buttons = []
    nav = []
    if page > 0:
        nav.append(btn("← Prev", f"a:uotp:{target['id']}:{page - 1}", "primary", "cross"))
    if (page + 1) < pages:
        nav.append(btn("Next →", f"a:uotp:{target['id']}:{page + 1}", "primary", "ok"))
    if nav:
        buttons.append(nav)
    buttons.append([btn("← User Profile", f"a:u:{target['id']}", "success", "id"), btn("← Admin", "a:home", "danger", "cross")])
    return "\n".join(lines), inline(buttons)


def admin_user_txn_wd_view(conn, target, page=0):
    page = max(0, int(page or 0))
    per_page = 8
    total_tx = int(one(conn, "SELECT COUNT(*) n FROM transactions WHERE user_id=?", (target["id"],))["n"])
    pages = max(1, (total_tx + per_page - 1) // per_page)
    if page >= pages:
        page = pages - 1
    txs = conn.execute(
        "SELECT type, amount_micro, note, created_at FROM transactions WHERE user_id=? ORDER BY id DESC LIMIT ? OFFSET ?",
        (target["id"], per_page, page * per_page),
    ).fetchall()
    pouts = conn.execute(
        "SELECT public_id, amount_micro, method, address, status, requested_at FROM payouts WHERE user_id=? ORDER BY id DESC LIMIT 5",
        (target["id"],),
    ).fetchall()
    un = f"@{esc(target['username'])}" if target["username"] else "—"
    lines = [
        f"{emo('cash')}  <b>USER TRANSACTIONS &amp; WITHDRAWALS</b>",
        "┈┈┈┈┈┈┈┈┈┈┈┈┈",
        f"👤 <b>{esc(target['first_name'] or target['telegram_id'])}</b> ({un} · <code>{esc(target['telegram_id'])}</code>)",
        f"• <b>Current Balance:</b> <b>{format_usd(balance(conn, target['id']))}</b>  ·  <b>TXNs:</b> <b>{format_count(total_tx)}</b> (Page {page + 1}/{pages})",
    ]
    if pouts:
        lines.extend(["", f"<b>Recent Withdrawals</b>"])
        for p in pouts:
            lines.append(
                f"• <code>{esc(p['public_id'])}</code>  <b>{format_usd(p['amount_micro'])}</b> ({esc(p['method'])}) — <b>{esc(str(p['status']).upper())}</b>\n"
                f"  <code>{esc(p['address'])}</code> · {esc(_fmt_bd_full(p['requested_at']))}"
            )
    lines.extend(["", f"<b>Ledger Transactions</b>"])
    if not txs:
        lines.append("<i>No transactions recorded yet.</i>")
    else:
        for tx in txs:
            amt = int(tx["amount_micro"] or 0)
            sign = "+" if amt >= 0 else "-"
            lines.append(
                f"• <b>{sign}{format_usd(abs(amt))}</b>  [{esc(tx['type'])}]  {esc(tx['note'] or '—')}\n"
                f"  🕒 {esc(_fmt_bd_full(tx['created_at']))}"
            )
    buttons = []
    nav = []
    if page > 0:
        nav.append(btn("← Prev", f"a:utxn:{target['id']}:{page - 1}", "primary", "cross"))
    if (page + 1) < pages:
        nav.append(btn("Next →", f"a:utxn:{target['id']}:{page + 1}", "primary", "ok"))
    if nav:
        buttons.append(nav)
    buttons.append([btn("← User Profile", f"a:u:{target['id']}", "success", "id"), btn("← Admin", "a:home", "danger", "cross")])
    return "\n".join(lines), inline(buttons)


def admin_balance_card(conn, target):
    bal = balance(conn, target["id"])
    try:
        tk_rate = float(setting(conn, "tk_rate", "125") or 125)
    except ValueError:
        tk_rate = 125.0
    un = f"@{esc(target['username'])}" if target["username"] else "—"
    text = (
        f"{emo('wallet')}  <b>Adjust User Balance</b>\n"
        "┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
        f"User: <b>{esc(target['first_name'] or target['telegram_id'])}</b> ({un})\n"
        f"UID: <code>{esc(target['telegram_id'])}</code>\n"
        f"Current Balance: <b>{format_usd(bal)}</b> ({_format_usdt(bal)} USDT / {_format_tk(bal, tk_rate)} TK)"
    )
    kb = inline([
        [
            btn("Add Balance", f"a:balu:{target['id']}:add", "success", "plus"),
            btn("Deduct Balance", f"a:balu:{target['id']}:sub", "danger", "cross"),
        ],
        [btn("← Admin", "a:home", "danger", "cross")],
    ])
    return text, kb


def user_stats(conn, user_id):
    start, end = bd_bounds()
    day = bd_day()
    month_start = datetime.now(BD).replace(day=1, hour=0, minute=0, second=0, microsecond=0)
    month = month_start.astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    return one(
        conn,
        """
        SELECT
          (SELECT COALESCE(SUM(amount_micro),0) FROM transactions WHERE user_id=?) AS balance_micro,
          (SELECT COALESCE(SUM(amount_micro),0) FROM transactions WHERE user_id=? AND type='earning' AND COALESCE(note,'')!='imported balance' AND created_at>=? AND created_at<?) AS today_earn,
          (
            (SELECT COUNT(*) FROM otp_mail WHERE user_id=? AND created_at>=? AND created_at<?)
            + (SELECT COALESCE(SUM(sms_count),0) FROM sms_traffic WHERE user_id=? AND traffic_date=? AND external_id NOT LIKE 'import-%')
          ) AS today_sms,
          (SELECT COALESCE(SUM(amount_micro),0) FROM transactions WHERE user_id=? AND type='earning' AND COALESCE(note,'')!='imported balance' AND created_at>=?) AS month_earn,
          (SELECT COALESCE(SUM(amount_micro),0) FROM transactions WHERE user_id=? AND type='earning') AS total_earn,
          (
            (SELECT COUNT(*) FROM otp_mail WHERE user_id=?)
            + (SELECT COALESCE(SUM(sms_count),0) FROM sms_traffic WHERE user_id=?)
          ) AS sms_count,
          (
            (SELECT COUNT(*) FROM otp_mail WHERE user_id=?)
            + (SELECT COALESCE(SUM(valid_count),0) FROM sms_traffic WHERE user_id=?)
          ) AS valid_count,
          (SELECT COALESCE(SUM(rejected_count),0) FROM sms_traffic WHERE user_id=?) AS rejected_count,
          (SELECT COALESCE(SUM(amount_micro),0) FROM payouts WHERE user_id=? AND status='paid') AS paid_micro,
          (SELECT COALESCE(SUM(amount_micro),0) FROM payouts WHERE user_id=? AND status IN ('pending','processing')) AS held_micro
        """,
        (user_id, user_id, start, end, user_id, start, end, user_id, day, user_id, month, user_id, user_id, user_id, user_id, user_id, user_id, user_id, user_id),
    )


def app_stats(conn, user_id):
    return conn.execute(
        """
        SELECT a.id,a.name,a.slug,a.rate_micro,
               COALESCE(SUM(s.sms_count),0) sms_count,
               COALESCE(SUM(s.valid_count),0) valid_count,
               COALESCE(SUM(s.earning_micro),0) earned_micro
        FROM applications a
        LEFT JOIN sms_traffic s ON s.application_id=a.id AND s.user_id=?
        WHERE a.is_active=1 OR s.id IS NOT NULL
        GROUP BY a.id ORDER BY a.sort_order,a.name
        """,
        (user_id,),
    ).fetchall()


def _slug(name):
    base = re.sub(r"[^a-z0-9]+", "", (name or "").lower())[:24] or "app"
    return base


def add_application(conn, name, rate_micro):
    name = (name or "").strip()[:40]
    if len(name) < 2 or "<" in name or ">" in name:
        raise ValueError("Send an application name, 2 to 40 characters.")
    slug = _slug(name)
    trial = slug
    n = 1
    while one(conn, "SELECT id FROM applications WHERE slug=?", (trial,)):
        n += 1
        if n > 40:
            raise ValueError("That application name is already in use.")
        trial = f"{slug}{n}"
    order = int(one(conn, "SELECT COALESCE(MAX(sort_order),0) n FROM applications")["n"]) + 1
    cur = conn.execute(
        "INSERT INTO applications(name,slug,rate_micro,is_active,sort_order) VALUES(?,?,?,1,?)",
        (name, trial, int(rate_micro), order),
    )
    return one(conn, "SELECT * FROM applications WHERE id=?", (cur.lastrowid,))


def parse_numbers(text):
    raw = (text or "").translate(str.maketrans("০১২৩৪৫৬৭৮৯", "0123456789"))
    found = []
    for chunk in re.split(r"[\s,;|]+", raw):
        digits = re.sub(r"\D", "", chunk)
        if digits.startswith("00") and len(digits) > 10:
            digits = digits[2:]
        if 8 <= len(digits) <= 16:
            found.append(digits)
    return list(dict.fromkeys(found))


def _used_cutoff():
    return (datetime.now(timezone.utc) - timedelta(hours=24)).strftime("%Y-%m-%dT%H:%M:%SZ")


def _fresh_clause(alias="n"):
    return (
        f"COALESCE({alias}.is_active,1)=1 "
        f"AND COALESCE({alias}.held,0)=0 "
        f"AND (COALESCE({alias}.used_at,'')='' OR {alias}.used_at<?) "
        f"AND NOT EXISTS (SELECT 1 FROM otp_hold h WHERE h.phone={alias}.phone) "
        f"AND NOT EXISTS (SELECT 1 FROM otp_log l WHERE l.phone={alias}.phone)"
    )



def _bd_uber_open(country):
    """Uber Bangladesh uploads are always newly added, with no 24h OTP skip."""
    try:
        name = str(country["name"] or "").strip().lower()
        app = str(country["app_name"] or "").strip().lower()
    except Exception:
        return False
    return name == "bangladesh" and app == "uber"


def _otp_skip_set(conn, country):
    """Phones already given to any user (with or without OTP) or marked used."""
    blocked = {
        row["phone"]
        for row in conn.execute("SELECT DISTINCT phone FROM otp_log")
    }
    for row in conn.execute("SELECT DISTINCT phone FROM otp_hold"):
        blocked.add(row["phone"])
    for row in conn.execute("SELECT DISTINCT phone FROM otp_mail"):
        blocked.add(row["phone"])
    for row in conn.execute(
        "SELECT phone FROM numbers WHERE is_active=0 OR COALESCE(used_at,'')!=''"
    ):
        blocked.add(row["phone"])
    return blocked


def store_numbers(conn, country, text, held=0, source_file=""):
    phones = parse_numbers(text)
    prefix = re.sub(r"\D", "", str(country["prefix"] or ""))
    src = str(source_file or "").strip()[:120]
    added = dup = skipped = 0
    kept = []
    otp_skipped = []
    blocked = _otp_skip_set(conn, country)
    stamp = now()
    conn.execute("BEGIN")
    try:
        for phone in phones:
            if prefix and not phone.startswith(prefix):
                skipped += 1
                continue
            if phone in blocked:
                otp_skipped.append(phone)
                continue
            kept.append(phone)
            try:
                conn.execute(
                    "INSERT INTO numbers(application_id,country_id,phone,is_active,held,source_file,created_at) VALUES(?,?,?,1,?,?,?)",
                    (country["application_id"], country["id"], phone, int(held), src, stamp),
                )
                added += 1
            except sqlite3.IntegrityError:
                dup += 1
                continue
        conn.execute("COMMIT")
    except Exception:
        conn.execute("ROLLBACK")
        raise
    return len(phones), added, dup, skipped, kept, otp_skipped


def bd_now():
    return datetime.now(timezone(timedelta(hours=6)))


def fresh_clock():
    dt = bd_now().replace(second=0, microsecond=0) + timedelta(minutes=1)
    dt = dt + timedelta(minutes=(15 - dt.minute % 15) % 15)
    off = 0 if dt.date() == bd_now().date() else 1
    return {"hour": dt.hour, "minute": dt.minute, "off": off}


def publish_dt(payload):
    base = bd_now() + timedelta(days=max(0, int(payload.get("off") or 0)))
    dt = base.replace(hour=int(payload.get("hour") or 0) % 24, minute=int(payload.get("minute") or 0) % 60, second=0, microsecond=0)
    if dt <= bd_now():
        dt += timedelta(days=1)
    return dt


def release_draft(conn, country_id):
    pending = one(
        conn,
        "SELECT id FROM schedules WHERE country_id=? AND kind='publish' AND status='pending'",
        (country_id,),
    )
    if pending:
        return
    conn.execute("UPDATE numbers SET held=0 WHERE country_id=? AND held=1", (country_id,))


def country_row(conn, country_id):
    return one(
        conn,
        f"""
        SELECT c.*, a.name app_name,
               (SELECT COUNT(*) FROM numbers n WHERE n.country_id=c.id AND {_fresh_clause("n")}
                  AND (
                    (COALESCE(c.prefix,'') != '' AND n.phone LIKE c.prefix || '%')
                    OR (COALESCE(c.prefix,'') = '' AND (COALESCE(c.dial,'') = '' OR n.phone LIKE c.dial || '%'))
                  )) stock,
               (SELECT COUNT(*) FROM numbers n WHERE n.country_id=c.id AND n.held=1) held
        FROM countries c JOIN applications a ON a.id=c.application_id
        WHERE c.id=?
        """,
        (_used_cutoff(), country_id),
    )


def upload_prompt(conn, country_id):
    row = country_row(conn, country_id)
    if not row:
        return None
    visible = "Visible" if row["is_active"] else "Hidden"
    draw_cnt = max(1, min(20, int((row["draw_count"] if "draw_count" in row.keys() else 1) or 1)))
    return (
        f"{emo('phone')}  <b>Upload Numbers</b>\n"
        f"┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
        f"<b>{esc(row['name'])}</b>  ·  {esc(row['app_name'])}\n"
        f"OTP Rate: <b>{format_usd(row['rate_micro'])}</b>  ·  Per User: <b>{draw_cnt} pcs</b>\n"
        f"Stock <b>{format_count(row['stock'])}</b>  ·  {visible}\n\n"
        "Send a .txt file, one number per line,\n"
        "or paste the numbers in a message.\n"
        "Type <b>cancel</b> to stop."
    )


_UPLOAD_STYLES = {
    "1": ("Table Card", "Bordered 3-column table (Country, Service, Qty)"),
    "2": ("New Stock Table", "NEW STOCK ADDED 2-column table + NUMBER BOT button"),
    "3": ("Upload Summary", "File uploaded successfully! detailed summary card"),
}


def _upload_style_id(conn):
    cur = str(setting(conn, "upload_style", "1") or "1").strip()
    return cur if cur in _UPLOAD_STYLES else "1"


def admin_upload_style_view(conn):
    cur = _upload_style_id(conn)
    lines = [
        f"{emo('sim')}  <b>NUMBER UPLOAD STYLE</b>",
        "┈┈┈┈┈┈┈┈┈┈┈┈┈",
        f"Active Style: <b>Style {cur} · {_UPLOAD_STYLES[cur][0]}</b>",
        "",
    ]
    for sid, (title, desc) in _UPLOAD_STYLES.items():
        mark = "✅" if sid == cur else "▫️"
        lines.append(f"{mark} <b>Style {sid}: {title}</b>\n    <i>{desc}</i>")
    kb = inline([
        [btn(f"Style 1 · {_UPLOAD_STYLES['1'][0]}", "a:ups:1", "success" if cur == "1" else "primary", "ok" if cur == "1" else "chart")],
        [btn(f"Style 2 · {_UPLOAD_STYLES['2'][0]}", "a:ups:2", "success" if cur == "2" else "primary", "ok" if cur == "2" else "spark")],
        [btn(f"Style 3 · {_UPLOAD_STYLES['3'][0]}", "a:ups:3", "success" if cur == "3" else "primary", "ok" if cur == "3" else "sim")],
        [btn("Preview Active Style", "a:ups_prev", "primary", "mail")],
        [btn("← Admin", "a:home", "danger", "cross")],
    ])
    return "\n".join(lines), kb


def _country_upload_marks(conn, country):
    app_name = str(country["app_name"] or "OTP").strip()
    country_name = str(country["name"] or "Unknown").strip()
    app = one(conn, "SELECT icon, slug FROM applications WHERE id=?", (country["application_id"],)) if country.get("application_id") else None
    slug = (app["slug"] if app and app["slug"] else "") or re.sub(r"[^a-z0-9]", "", app_name.lower())
    if slug not in APPS:
        for key in APPS:
            if key != "other" and key in slug:
                slug = key
                break
    if app and str(app["icon"] or "").isdigit():
        _aid, fb = APPS.get(slug, APPS["other"])
        svc_mark = sticker(app["icon"], fb)
    else:
        svc_mark = app_emo(slug)
    _iso, plain_flag = _iso_flag(country.get("dial") or country.get("prefix") or "", country_name)
    if plain_flag == "🏳️":
        plain_flag = "🌍"
    saved_flag = str(country.get("icon") or "").strip()
    flag = _flag_mark(saved_flag, plain_flag)
    return app_name, country_name, svc_mark, flag, plain_flag


def upload_done(country, seen, added, dup, skipped=0, otp_skipped=None, conn=None):
    style = _upload_style_id(conn) if conn is not None else "1"
    _saved_flag = str(country["icon"] or "")
    _iso, plain_flag = _iso_flag(country["dial"] or country["prefix"] or "", country["name"] or "")
    if plain_flag == "🏳️":
        plain_flag = "🌍"
    flag = _flag_mark(_saved_flag, plain_flag)
    flag_pfx = (flag + "  ") if ("<tg-emoji" in flag or _FLAG_PAIR.search(flag)) else ""
    prefix = str(country["prefix"] or "").strip()
    skip_line = f"{emo('cross')}  Wrong prefix  ·  <b>{format_count(skipped)}</b>\n" if skipped else ""
    otp_skipped = list(otp_skipped or [])
    otp_line = ""
    if otp_skipped:
        shown = "\n".join(f"<code>{esc(phone)}</code>" for phone in otp_skipped[:20])
        more = f"\n… {format_count(len(otp_skipped) - 20)} more" if len(otp_skipped) > 20 else ""
        otp_line = (
            f"{emo('cross')}  Already used / given  ·  <b>{format_count(len(otp_skipped))}</b>\n"
            f"{shown}{more}\n"
        )
    if style == "3":
        svc_mark = ""
        if conn is not None:
            _app_name, _c_name, svc_mark, flag, _pf = _country_upload_marks(conn, dict(country))
        svc_val = f"{svc_mark} {esc(country['app_name'])}" if svc_mark else f"{emo('pin')} {esc(country['app_name'])}"
        range_label = f"{flag} {esc(country['name'])} ({esc(prefix)})" if prefix else f"{flag} {esc(country['name'])}"
        extra_notes = ""
        if skip_line:
            extra_notes += f"\n{skip_line.rstrip()}"
        if otp_line:
            extra_notes += f"\n{otp_line.rstrip()}"
        text = (
            f"{emo('ok_green')} <b>File uploaded successfully!</b>\n"
            "───────────────────\n"
            f"{emo('pin')} <b>Service:</b> {svc_val}\n"
            f"{emo('globe')} <b>Country:</b> {flag} {esc(country['name'])}\n"
            f"{emo('tag')} <b>Range / Pool:</b> {range_label}\n"
            f"{emo('traffic')} <b>Numbers in file:</b> {int(seen or 0)} pcs\n"
            f"{emo('rocket')} <b>Newly added:</b> {int(added or 0)} pcs\n"
            f"{emo('trash')} <b>Duplicates skipped:</b> {int(dup or 0)} pcs"
            f"{extra_notes}"
        )
    else:
        prefix_line = f"{emo('link')}  Prefix  ·  <b>{esc(prefix)}</b>\n" if prefix else f"{emo('link')}  Prefix  ·  <b>Free</b>\n"
        tail = "These numbers are live on Get Number." if added else "No new numbers went live."
        text = (
            f"{emo('ok')}  <b>File uploaded successfully</b>\n"
            f"┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
            f"{emo('phone')}  Service  ·  <b>{esc(country['app_name'])}</b>\n"
            f"{flag_pfx}Country  ·  <b>{esc(country['name'])}</b>\n"
            f"{prefix_line}"
            f"{emo('sim')}  Numbers in file  ·  <b>{format_count(seen)}</b>\n"
            f"{emo('ok')}  Newly added  ·  <b>{format_count(added)}</b>\n"
            f"{emo('cross')}  Duplicates skipped  ·  <b>{format_count(dup)}</b>\n"
            f"{skip_line}"
            f"{otp_line}\n"
            f"{tail}"
        )
    cid = country["id"]
    markup = inline([
        [btn("Schedule this stock", f"a:pub:{cid}", "success", "cal")],
        [btn("← Country", f"a:c:{cid}", "danger", "cross")],
    ])
    return text, markup


def upload_channel_card(conn, country, added, seen=None, dup=0, skipped=0):
    cdict = dict(country)
    app_name, country_name, svc_mark, flag, plain_flag = _country_upload_marks(conn, cdict)
    flag_btn_id = _flag_id(cdict.get("icon"), plain_flag) or ICONS["bot"][0]
    c_upper = country_name.upper()
    s_upper = app_name.upper()
    qty = int(added or 0)
    seen_val = int(seen if seen is not None else qty)
    dup_val = int(dup or 0)
    style = _upload_style_id(conn)
    bot_url = _ensure_bot_link() or _BOT_LINK or "https://t.me/Sms_Zones_Bot"
    if style == "2":
        rich_html = (
            f"<p>{emo('support')} <b>NEW STOCK ADDED</b></p>"
            "<table bordered>"
            f"<tr><td>{emo('globe')} COUNTRY</td><td>{flag} {esc(c_upper)}</td></tr>"
            f"<tr><td>{emo('bot')} SERVICE</td><td>{svc_mark} {esc(s_upper)}</td></tr>"
            f"<tr><td>{emo('traffic')} QUANTITY</td><td>{qty}</td></tr>"
            "</table>"
        )
        fallback_text = (
            f"{emo('support')} <b>NEW STOCK ADDED</b>\n"
            "───────────────────\n"
            f"{emo('globe')} <b>COUNTRY:</b> {flag} {esc(c_upper)}\n"
            f"{emo('bot')} <b>SERVICE:</b> {svc_mark} {esc(s_upper)}\n"
            f"{emo('traffic')} <b>QUANTITY:</b> {qty}"
        )
        markup = inline([[{
            "text": "NUMBER BOT",
            "url": f"{bot_url}?start=get",
            "icon_custom_emoji_id": flag_btn_id,
            "style": "primary",
        }]])
        return rich_html, markup, fallback_text
    if style == "3":
        prefix = str(cdict.get("prefix") or "").strip()
        range_label = f"{flag} {esc(country_name)} ({esc(prefix)})" if prefix else f"{flag} {esc(country_name)}"
        card_text = (
            f"{emo('ok_green')} <b>File uploaded successfully!</b>\n"
            "───────────────────\n"
            f"{emo('pin')} <b>Service:</b> {svc_mark} {esc(app_name)}\n"
            f"{emo('globe')} <b>Country:</b> {flag} {esc(country_name)}\n"
            f"{emo('tag')} <b>Range / Pool:</b> {range_label}\n"
            f"{emo('traffic')} <b>Numbers in file:</b> {seen_val} pcs\n"
            f"{emo('rocket')} <b>Newly added:</b> {qty} pcs\n"
            f"{emo('trash')} <b>Duplicates skipped:</b> {dup_val} pcs"
        )
        markup = inline([[{
            "text": "NUMBER BOT",
            "url": f"{bot_url}?start=get",
            "icon_custom_emoji_id": flag_btn_id,
            "style": "primary",
        }]])
        return None, markup, card_text
    rich_html = (
        f"<p>{svc_mark} <b>New Numbers Added!</b> {flag}</p>"
        "<table bordered>"
        "<tr><td>Country</td><td>Service</td><td>Qty</td></tr>"
        f"<tr><td>{flag} {esc(c_upper)}</td><td>{svc_mark} {esc(s_upper)}</td><td>{emo('traffic')} {qty}</td></tr>"
        "</table>"
    )
    fallback_text = (
        f"{svc_mark} <b>New Numbers Added!</b> {flag}\n\n"
        f"• <b>Country:</b> {flag} {esc(c_upper)}\n"
        f"• <b>Service:</b> {svc_mark} {esc(s_upper)}\n"
        f"• <b>Qty:</b> {emo('traffic')} {qty}"
    )
    markup = inline([[{
        "text": "Click Here to Get Your Number Instantly!!",
        "url": f"{bot_url}?start=get",
        "icon_custom_emoji_id": ICONS["ok_green"][0],
        "style": "primary",
    }]])
    return rich_html, markup, fallback_text


def post_upload_card(conn, tg, country, added, seen=None, dup=0, skipped=0):
    chat = setting(conn, "channel_chat", "").strip()
    if not re.fullmatch(r"-?\d{6,20}", chat):
        chs = get_channels(conn)
        for item in chs:
            if re.fullmatch(r"-?\d{6,20}", str(item.get("chat_id") or "")):
                chat = str(item["chat_id"])
                break
    if not re.fullmatch(r"-?\d{6,20}", chat):
        return False
    rich_html, markup, fallback_text = upload_channel_card(conn, country, added, seen=seen, dup=dup, skipped=skipped)
    if rich_html:
        sent = tg.send_rich(chat, rich_html, markup, fallback_text)
    else:
        sent = tg.send(chat, fallback_text, markup)
    if not sent.get("ok"):
        print("channel upload failed", sent, flush=True)
        return False
    return True


def show_country(conn, country_id):
    conn.execute("UPDATE countries SET is_active=1 WHERE id=?", (country_id,))
    conn.execute(
        "UPDATE schedules SET status='cancelled' WHERE country_id=? AND kind='hide' AND status='pending'",
        (country_id,),
    )
    for key in list(_BOARD_CACHE):
        if str(key).startswith("stock:"):
            _BOARD_CACHE.pop(key, None)


def _mask_phone(phone):
    digits = re.sub(r"\D", "", phone or "")
    if len(digits) < 8:
        return digits
    return digits[:4] + "····" + digits[-3:]


def extract_otp(body):
    text = str(body or "")
    if not text.strip():
        return ""
    masked = re.sub(r"\b20\d{2}[-/.]\d{1,2}[-/.]\d{1,2}\b", " ", text)
    masked = re.sub(r"\b\d{1,2}[-/.]\d{1,2}[-/.]20\d{2}\b", " ", masked)
    masked = re.sub(r"\b\d{1,2}:\d{2}(?::\d{2})?\b", " ", masked)
    keyword = re.search(
        r"(?:code|otp|pin|verification|passcode|token|mã|xác minh|xac minh|bảo mật|bao mat|код|пароль|коড|কোড)",
        masked,
        re.I,
    )
    for pat in (r"(?<!\d)(\d{3})[- ](\d{3})(?!\d)", r"(?<!\d)(\d{4})[- ](\d{4})(?!\d)"):
        dashed = re.search(pat, masked)
        if dashed:
            return dashed.group(1) + dashed.group(2)
    if keyword:
        after_kw = masked[keyword.end():]
        split4 = re.search(r"(?<!\d)(\d{2})[- ](\d{2})(?!\d)", after_kw)
        if split4:
            return split4.group(1) + split4.group(2)
    found = re.findall(r"(?<!\d)(\d{4,8})(?!\d)", masked)
    years = {"2024", "2025", "2026", "2027", "2028", "2029", "2030"}
    non_year = [item for item in found if item not in years]
    pool_all = non_year or (found if keyword else [])
    if pool_all:
        six = [item for item in pool_all if len(item) == 6]
        pool = six or pool_all
        if keyword:
            after = masked[keyword.end():]
            for item in pool:
                if item in after:
                    return item
        return pool[-1]
    split4_any = re.search(r"(?<!\d)(\d{2})[- ](\d{2})(?!\d)", masked)
    if split4_any:
        return split4_any.group(1) + split4_any.group(2)
    if keyword:
        after_kw = masked[keyword.end():]
        alpha = re.search(r"^\s*(?:is|code|:|=|-|—|\s)*([A-Z0-9]{4,10})\b", after_kw, re.I)
        if alpha:
            tok = alpha.group(1).strip()
            if sum(ch.isdigit() for ch in tok) >= 2:
                return tok
    return ""


def hold_numbers(conn, user, country, phones, source_map=None):
    stamp = now()
    fresh = []
    smap = source_map or {}
    for phone in phones:
        digits = re.sub(r"\D", "", phone)
        if not digits:
            continue
        fresh.append(digits)
        src_file = str(smap.get(digits) or smap.get(phone) or "")[:120]
        conn.execute(
            """
            INSERT INTO otp_hold(phone,user_id,telegram_id,app_name,country_name,country_id,dial,source_file,created_at,released_at)
            VALUES(?,?,?,?,?,?,?,?,?,'')
            ON CONFLICT(phone) DO UPDATE SET
              user_id=excluded.user_id, telegram_id=excluded.telegram_id, app_name=excluded.app_name,
              country_name=excluded.country_name, country_id=excluded.country_id, dial=excluded.dial,
              source_file=excluded.source_file, created_at=excluded.created_at, released_at=''
            """,
            (
                digits,
                user["id"],
                str(user["telegram_id"]),
                (country["app_name"] if country else ""),
                (country["name"] if country else ""),
                country["id"] if country and "id" in country.keys() else None,
                (country["dial"] if country and "dial" in country.keys() else ""),
                src_file,
                stamp,
            ),
        )
    if fresh:
        marks = ",".join("?" for _ in fresh)
        conn.execute(
            f"UPDATE otp_hold SET released_at=? WHERE user_id=? AND released_at='' AND phone NOT IN ({marks})",
            (stamp, user["id"], *fresh),
        )
    else:
        conn.execute(
            "UPDATE otp_hold SET released_at=? WHERE user_id=? AND released_at=''",
            (stamp, user["id"]),
        )
    cutoff = (datetime.now(timezone.utc) - timedelta(minutes=15)).strftime("%Y-%m-%dT%H:%M:%SZ")
    conn.execute(
        "DELETE FROM otp_hold WHERE user_id=? AND released_at!='' AND released_at<?",
        (user["id"], cutoff),
    )


def take_upload(conn, tg, chat_id, tid, text, state, payload):
    cid = int(payload.get("id") or 0)
    if (text or "").strip().lower() == "cancel":
        clear_state(conn, tid)
        board = country_board(conn, cid)
        text_out, markup = board if board else numbers_board(conn)
        return tg.send(chat_id, text_out, markup)
    country = country_row(conn, cid)
    if not country:
        raise ValueError("Country not found.")
    src_file = str((payload or {}).get("file_name") or "").strip()[:120] or "Manual Paste"
    seen, added, dup, skipped, kept, otp_skipped = store_numbers(conn, country, text, source_file=src_file)
    if not seen:
        raise ValueError("No numbers found. One number per line, or send a .txt file.")
    show_country(conn, country["id"])
    set_state(conn, tid, state, payload)
    done = upload_done(country, seen, added, dup, skipped, otp_skipped, conn=conn)
    if added > 0:
        note = "" if post_upload_card(conn, tg, country, added, seen=seen, dup=dup, skipped=skipped) else "\n\nCould not post this card to the main channel. Make the bot an admin there."
    else:
        note = ""
    return tg.send(chat_id, done[0] + note, done[1])


def numbers_board(conn):
    rows = conn.execute(
        f"""
        SELECT a.id, a.name, a.icon,
               (SELECT COUNT(*) FROM countries c WHERE c.application_id=a.id) total,
               (SELECT COUNT(*) FROM countries c WHERE c.application_id=a.id AND c.is_active=1) live,
               (SELECT COUNT(*) FROM numbers n JOIN countries c ON c.id=n.country_id
                 WHERE c.application_id=a.id AND {_fresh_clause("n")}
                   AND (
                     (COALESCE(c.prefix,'') != '' AND n.phone LIKE c.prefix || '%')
                     OR (COALESCE(c.prefix,'') = '' AND (COALESCE(c.dial,'') = '' OR n.phone LIKE c.dial || '%'))
                   )) stock
        FROM applications a ORDER BY a.sort_order, a.id
        """,
        (_used_cutoff(),),
    ).fetchall()
    live = sum(r["live"] for r in rows)
    hidden = sum(r["total"] - r["live"] for r in rows)
    stock = sum(r["stock"] for r in rows)
    lines = [
        f"{emo('sim')}  <b>Number Management</b>",
        "┈┈┈┈┈┈┈┈┈┈┈┈┈",
        f"{emo('phone')}  Apps     ·  <b>{format_count(len(rows))}</b>",
        f"{emo('ok')}  Live     ·  <b>{format_count(live)}</b>  ·  hidden  <b>{format_count(hidden)}</b>",
        f"{emo('sim')}  Stock    ·  <b>{format_count(stock)}</b>",
        "",
        "Choose an app." if rows else "Add a country to get started.",
    ]
    buttons = [[btn("Upload Numbers", "a:upnew", "success", "plus")]]
    for row in rows:
        label = f"{row['name']}  ·  {row['live']}/{row['total']}  ·  {row['stock']}"
        icon = row["icon"] if str(row["icon"]).isdigit() else "phone"
        buttons.append([
            btn(label[:32], f"a:n:{row['id']}", "success" if row["live"] else "primary", icon),
            btn("✕", f"a:ax:{row['id']}", "danger", "cross"),
        ])
    buttons.append([btn("Add Country", "a:cadd", "success", "plus")])
    buttons.append([btn("Schedules", "a:jobs", "primary", "cal"), btn("Logos", "a:logos", "primary", "spark")])
    buttons.append([btn("Excel", "a:xnum", "primary", "chart")])
    if stock:
        buttons.append([btn("Delete all numbers", "a:wall", "danger", "cross")])
    buttons.append([btn("← Back", "a:close", "danger", "cross")])
    return "\n".join(lines), inline(buttons)


def app_board(conn, app_id):
    app = one(conn, "SELECT * FROM applications WHERE id=?", (app_id,))
    if not app:
        return None
    rows = conn.execute(
        f"""
        SELECT c.*,
               (SELECT COUNT(*) FROM numbers n WHERE n.country_id=c.id AND {_fresh_clause("n")}
                  AND (
                    (COALESCE(c.prefix,'') != '' AND n.phone LIKE c.prefix || '%')
                    OR (COALESCE(c.prefix,'') = '' AND (COALESCE(c.dial,'') = '' OR n.phone LIKE c.dial || '%'))
                  )) stock
        FROM countries c WHERE c.application_id=? ORDER BY c.id DESC
        """,
        (_used_cutoff(), app_id),
    ).fetchall()
    live = sum(1 for r in rows if r["is_active"])
    stock = sum(r["stock"] for r in rows)
    lines = [
        f"{emo('phone')}  <b>{esc(app['name'])}</b>",
        "┈┈┈┈┈┈┈┈┈┈┈┈┈",
        f"{emo('ok')}  <b>{format_count(live)}</b> live  ·  {emo('lock')}  <b>{format_count(len(rows) - live)}</b> hidden  ·  {emo('sim')}  <b>{format_count(stock)}</b>",
        "" if rows else "No countries under this app.",
    ]
    buttons = []
    for row in rows:
        mark = "ON" if row["is_active"] else "OFF"
        label = f"{mark}  {row['name']}  ·  {row['stock']}  ·  {format_usd(row['rate_micro'])}"
        icon = row["icon"] if str(row["icon"]).isdigit() else "phone"
        buttons.append([btn(label[:40], f"a:c:{row['id']}", "success" if row["is_active"] else "danger", icon)])
    buttons.append([btn("Add Country", f"a:cadd:{app_id}", "success", "plus")])
    buttons.append([btn("← Numbers", "a:numbers", "primary", "sim")])
    return "\n".join(lines), inline(buttons)


def country_board(conn, country_id):
    row = country_row(conn, country_id)
    if not row:
        return None
    flag = sticker(row["icon"], "🏳") + "  " if str(row["icon"]).isdigit() else f"{emo('phone')}  "
    dial = f"+{esc(row['dial'])}" if row["dial"] else "—"
    stock_s = format_count(row["stock"])
    if row["held"]:
        stock_s += f"  +{format_count(row['held'])} held"
    draw_cnt = max(1, min(20, int((row["draw_count"] if "draw_count" in row.keys() else 1) or 1)))
    lines = [
        f"{flag}<b>{esc(row['name'])}</b>",
        f"{esc(row['app_name'])}  ·  {dial}",
        "┈┈┈┈┈┈┈┈┈┈┈┈┈",
        f"{emo('ok' if row['is_active'] else 'lock')}  <b>{'Visible' if row['is_active'] else 'Hidden'}</b>  ·  {emo('phone')}  <b>{stock_s}</b>",
        f"{emo('cash')}  <b>{format_usd(row['rate_micro'])}</b> / OTP  ·  {emo('sim')}  <b>{draw_cnt}</b> / Draw  ·  {emo('link')}  <b>{dial}</b>",
        f"{emo('lock')}  {'CC on' if row['show_cc'] else 'CC off'}  ·  {emo('link')}  Prefix  <b>{esc(row['prefix']) if row['prefix'] else 'Free'}</b>",
    ]
    buttons = [
        [btn("Upload Numbers", f"a:cup:{row['id']}", "success", "plus")],
        [
            btn("Hide" if row["is_active"] else "Show", f"a:ct:{row['id']}", "danger" if row["is_active"] else "success", "lock"),
            btn("Hide CC" if row["show_cc"] else "Show CC", f"a:cc:{row['id']}", "danger" if row["show_cc"] else "success", "key"),
        ],
        [btn("Schedule", f"a:pub:{row['id']}", "primary", "cal"), btn(f"Numbers/Draw  {draw_cnt}", f"a:cdc:{row['id']}", "primary", "sim")],
        [
            btn("Payout", f"a:cp:{row['id']}", "primary", "cash"),
            btn("Dial Code", f"a:ck:{row['id']}", "primary", "link"),
        ],
        [btn("Prefix  Free" if not row["prefix"] else f"Prefix  {row['prefix']}", f"a:pfx:{row['id']}", "primary", "key")],
        [
            btn("Flag", f"a:fg:{row['id']}", "primary", "spark"),
            btn("Name", f"a:cm:{row['id']}", "primary", "pen"),
        ],
        [btn("Numbers", f"a:cl:{row['id']}", "primary", "phone")],
        [btn("Delete", f"a:cx:{row['id']}", "danger", "cross")],
        [btn("← Back", f"a:n:{row['application_id']}", "danger", "cross")],
    ]
    return "\n".join(lines), inline(buttons)


def drop_app(conn, app_id):
    app_id = int(app_id or 0)
    if not app_id or not one(conn, "SELECT id FROM applications WHERE id=?", (app_id,)):
        return False
    cids = [r["id"] for r in conn.execute("SELECT id FROM countries WHERE application_id=?", (app_id,))]
    conn.execute("BEGIN IMMEDIATE")
    try:
        if cids:
            marks = ",".join("?" * len(cids))
            conn.execute(f"DELETE FROM numbers WHERE country_id IN ({marks})", cids)
            conn.execute(f"DELETE FROM schedules WHERE country_id IN ({marks})", cids)
        conn.execute("DELETE FROM numbers WHERE application_id=?", (app_id,))
        conn.execute("DELETE FROM countries WHERE application_id=?", (app_id,))
        conn.execute("DELETE FROM applications WHERE id=?", (app_id,))
        conn.execute("COMMIT")
    except Exception:
        conn.execute("ROLLBACK")
        raise
    for key in list(_BOARD_CACHE):
        if str(key).startswith("stock:"):
            _BOARD_CACHE.pop(key, None)
    return True


def country_numbers(conn, country_id):
    row = one(conn, "SELECT id, name FROM countries WHERE id=?", (country_id,))
    if not row:
        return None
    total = int(one(conn, "SELECT COUNT(*) n FROM numbers WHERE country_id=?", (country_id,))["n"])
    nums = conn.execute(
        "SELECT id, phone FROM numbers WHERE country_id=? ORDER BY id DESC LIMIT 15",
        (country_id,),
    ).fetchall()
    lines = [
        f"{emo('phone')}  <b>{esc(row['name'])}</b>",
        "┈┈┈┈┈┈┈┈┈┈┈┈┈",
        f"Numbers  ·  <b>{format_count(total)}</b>",
        "Tap a number to delete it." if nums else "No numbers in this country.",
    ]
    buttons = [[btn(n["phone"], f"a:cph:{n['id']}", "danger", "cross")] for n in nums]
    if total:
        buttons.append([btn("Delete all numbers", f"a:cwa:{country_id}", "danger", "cross")])
    buttons.append([btn("← Country", f"a:c:{country_id}", "primary", "phone")])
    return "\n".join(lines), inline(buttons)


def time_view(payload):
    dt = publish_dt(payload)
    label = dt.strftime("%I:%M %p").lstrip("0")
    day = "today" if dt.date() == bd_now().date() else "tomorrow"
    cid = payload.get("id")
    text = (
        f"{emo('cal')}  <b>Pick publish time</b>\n"
        f"┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
        f"Bangladesh  ·  <b>{label}</b>  ·  {day}  {dt.strftime('%d %b')}\n\n"
        "Pick a time. This stock stays off Get Number until then."
    )
    markup = inline([
        [btn("Now", "a:tnow", "success", "ok"), btn("+15m", "a:tm:15", "primary", "cal"), btn("+30m", "a:tm:30", "primary", "cal")],
        [btn("+1h", "a:tm:60", "primary", "cal"), btn("Tonight 8 PM", "a:tpm", "primary", "lock")],
        [btn("Confirm", "a:tgo", "success", "ok")],
        [btn("← Country", f"a:c:{cid}", "danger", "cross")],
    ])
    return text, markup


def jobs_board(conn):
    rows = conn.execute(
        "SELECT * FROM schedules WHERE status='pending' ORDER BY run_at LIMIT 20"
    ).fetchall()
    pub = sum(1 for r in rows if r["kind"] == "publish")
    hide = sum(1 for r in rows if r["kind"] == "hide")
    lines = [
        f"{emo('cal')}  <b>Schedules</b>",
        "┈┈┈┈┈┈┈┈┈┈┈┈┈",
        f"Publish  ·  <b>{pub}</b>  ·  Auto hide  ·  <b>{hide}</b>",
        "" if rows else "No pending schedules.",
    ]
    buttons = []
    for job in rows:
        country = one(conn, "SELECT name FROM countries WHERE id=?", (job["country_id"],))
        name = (country["name"] if country else "Country")[:16]
        when = job["run_at"]
        try:
            dt = datetime.strptime(job["run_at"], "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=timezone.utc)
            when = dt.astimezone(timezone(timedelta(hours=6))).strftime("%d %b, %I:%M %p").lstrip("0")
        except ValueError:
            when = job["run_at"][11:16] if len(job["run_at"]) >= 16 else job["run_at"]
        kind = "Live" if job["kind"] == "publish" else "Hide"
        buttons.append([
            btn(f"{kind}  {name}  ·  {when}"[:40], f"a:jnow:{job['id']}", "success" if job["kind"] == "publish" else "danger", "cal"),
            btn("Cancel", f"a:jcx:{job['id']}", "danger", "cross"),
        ])
    buttons.append([btn("← Numbers", "a:numbers", "primary", "sim")])
    return "\n".join(lines), inline(buttons)


def logos_board(conn):
    rows = conn.execute("SELECT id, name, icon FROM applications ORDER BY sort_order, id").fetchall()
    lines = [
        f"{emo('spark')}  <b>Service Logos</b>",
        "┈┈┈┈┈┈┈┈┈┈┈┈┈",
        f"Services  ·  <b>{len(rows)}</b>",
        "Tap a service to set its sticker.",
    ]
    buttons = []
    for row in rows:
        icon = row["icon"] if str(row["icon"]).isdigit() else "spark"
        buttons.append([
            btn(f"{row['name']}"[:32], f"a:lg:{row['id']}", "primary", icon),
            btn("✕", f"a:lx:{row['id']}", "danger", "cross"),
        ])
    buttons.append([btn("Add service", "a:lgn", "success", "plus")])
    buttons.append([btn("← Numbers", "a:numbers", "primary", "sim")])
    return "\n".join(lines), inline(buttons)


HIDE_WINDOWS = (
    ("Today  6:00 – 7:00 AM", 6, 7),
    ("Today  7:00 – 8:00 AM", 7, 8),
    ("Today  8:00 – 9:00 AM", 8, 9),
    ("Today  9:00 – 10:00 AM", 9, 10),
    ("Tonight  8:00 – 9:00 PM", 20, 21),
    ("Tonight  9:00 – 10:00 PM", 21, 22),
)


def hide_board(conn, country_id):
    row = country_row(conn, country_id)
    if not row:
        return None
    visible = "Visible" if row["is_active"] else "Hidden"
    text = (
        f"{emo('lock')}  <b>Auto Hide</b>\n"
        f"┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
        f"<b>{esc(row['name'])}</b>  ·  {visible}\n\n"
        "Pick a window in Bangladesh time.\n"
        "A random minute inside it hides the country."
    )
    buttons = [[btn(label, f"a:aw:{country_id}:{start}:{end}", "primary", "cal")] for label, start, end in HIDE_WINDOWS]
    buttons.append([btn("Custom window", f"a:ahc:{country_id}", "primary", "pen")])
    buttons.append([btn("← Country", f"a:c:{country_id}", "danger", "cross")])
    return text, inline(buttons)


def queue_hide(conn, country_id, start_h, end_h):
    now_bd = bd_now()
    start = now_bd.replace(hour=start_h % 24, minute=0, second=0, microsecond=0)
    end = now_bd.replace(hour=end_h % 24, minute=0, second=0, microsecond=0)
    if end <= start:
        end += timedelta(days=1)
    if end <= now_bd:
        start += timedelta(days=1)
        end += timedelta(days=1)
    span = max(60, int((end - start).total_seconds()))
    hide_at = start + timedelta(seconds=secrets.randbelow(span))
    run_at = hide_at.astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    conn.execute(
        "INSERT INTO schedules(country_id,kind,run_at,status,note,created_at) VALUES(?,?,?,'pending',?,?)",
        (country_id, "hide", run_at, hide_at.strftime("%H:%M"), now()),
    )
    return hide_at


def run_due(conn, tg):
    rows = conn.execute("SELECT * FROM schedules WHERE status='pending' AND run_at<=?", (now(),)).fetchall()
    for job in rows:
        if job["kind"] == "hide":
            conn.execute("UPDATE schedules SET status='cancelled' WHERE id=?", (job["id"],))
            continue
        if job["kind"] == "publish":
            conn.execute("UPDATE numbers SET held=0 WHERE country_id=? AND held=1", (job["country_id"],))
            conn.execute("UPDATE countries SET is_active=1 WHERE id=?", (job["country_id"],))
        conn.execute("UPDATE schedules SET status='done' WHERE id=?", (job["id"],))


def add_tx(conn, user_id, tx_type, amount, key, note=""):
    old = one(conn, "SELECT * FROM transactions WHERE idempotency_key=?", (key,))
    if old:
        return old
    cur = conn.execute(
        "INSERT INTO transactions(public_id,user_id,type,amount_micro,idempotency_key,note,created_at) VALUES('pending',?,?,?,?,?,?)",
        (user_id, tx_type, int(amount), key, note, now()),
    )
    pid = f"TX{cur.lastrowid:08d}"
    conn.execute("UPDATE transactions SET public_id=? WHERE id=?", (pid, cur.lastrowid))
    return one(conn, "SELECT * FROM transactions WHERE id=?", (cur.lastrowid,))


PAYS = (
    ("bkash", "bKash", "bkash"),
    ("nagad", "Nagad", "nagad"),
    ("binance", "Binance", "binance"),
)
PAY_BY = {kind: {"title": title, "icon": icon} for kind, title, icon in PAYS}


def pay_map(conn, user_id):
    rows = conn.execute("SELECT kind, value FROM pay_accounts WHERE user_id=?", (user_id,)).fetchall()
    return {r["kind"]: r["value"] for r in rows if r["kind"] in PAY_BY}


def save_pay(conn, user_id, kind, value):
    conn.execute(
        "INSERT INTO pay_accounts(user_id,kind,value,updated_at) VALUES(?,?,?,?) "
        "ON CONFLICT(user_id,kind) DO UPDATE SET value=excluded.value, updated_at=excluded.updated_at",
        (user_id, kind, value, now()),
    )


def parse_pay(kind, text):
    raw = (text or "").strip()
    if kind in {"bkash", "nagad"}:
        digits = re.sub(r"\D", "", raw)
        if digits.startswith("880") and len(digits) == 13:
            digits = "0" + digits[3:]
        if not re.fullmatch(r"01[3-9]\d{8}", digits):
            raise ValueError(f"Send a valid {PAY_BY[kind]['title']} number. 11 digits, example 01712345678.")
        return digits
    if kind == "binance":
        if not (re.fullmatch(r"\d{6,12}", raw) or re.fullmatch(r"[A-Za-z0-9._+\-@]{5,64}", raw)):
            raise ValueError("Send a valid Binance UID (6-12 digits), Pay email, or wallet address.")
        return raw
    raise ValueError("Unknown payment window.")


def _pay_line(kind, title, icon, value):
    if value:
        tail = f"<code>{esc(value)}</code>"
    elif kind == "binance":
        tail = "Add user ID"
    else:
        tail = "Add number"
    return f"{emo(icon)}  <b>{title}</b>   ·   {tail}"



def total_users_balance(conn):
    """Read-only sum of every user wallet from transactions."""
    row = one(
        conn,
        """
        SELECT
          COALESCE(SUM(amount_micro),0) AS total_micro,
          COUNT(DISTINCT user_id) AS with_tx
        FROM transactions
        """,
    )
    users = int(one(conn, "SELECT COUNT(*) n FROM users")["n"])
    positive = int(one(
        conn,
        """
        SELECT COUNT(*) n FROM (
          SELECT user_id
          FROM transactions
          GROUP BY user_id
          HAVING COALESCE(SUM(amount_micro),0) > 0
        )
        """,
    )["n"])
    return {
        "total_micro": int(row["total_micro"] or 0),
        "users": users,
        "with_tx": int(row["with_tx"] or 0),
        "positive": positive,
    }


def total_balance_view(conn):
    info = total_users_balance(conn)
    text = (
        f"{emo('wallet')}  <b>Total Balance</b>\n"
        "┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
        f"{emo('cash')}  All users  ·  <b>{format_usd(info['total_micro'])}</b>\n"
        f"{emo('people')}  Accounts  ·  <b>{format_count(info['users'])}</b>\n"
        f"{emo('ok')}  With balance  ·  <b>{format_count(info['positive'])}</b>\n"
        "┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
        "Read only. No balances were changed."
    )
    return text, inline([[btn("Refresh", "a:tbal", "primary", "sync")], [btn("← Admin", "a:home", "danger", "cross")]])


def _format_usdt(micro):
    micro = int(micro or 0)
    if micro == 0:
        return "0.0"
    sign = "-" if micro < 0 else ""
    text = f"{abs(micro) / MICRO:.6f}".rstrip("0").rstrip(".")
    if "." not in text:
        text += ".0"
    return sign + text


def _format_tk(micro, tk_rate=125.0):
    micro = int(micro or 0)
    if micro == 0:
        return "0.0"
    return f"{(micro / MICRO) * float(tk_rate or 125.0):.2f}"


def _earn_per_otp(conn):
    row = one(
        conn,
        "SELECT MIN(rate_micro) mn, MAX(rate_micro) mx FROM countries WHERE is_active=1 AND rate_micro>0",
    )
    if row and row["mn"]:
        mn, mx = int(row["mn"]), int(row["mx"])
        if mn == mx:
            return _format_usdt(mn) + "$"
        return f"{_format_usdt(mn)}-{_format_usdt(mx)}$"
    return "0.0$"


def user_app_key(conn, user_id):
    k = f"appkey:{int(user_id)}"
    existing = (setting(conn, k, "") or "").strip()
    if re.fullmatch(r"[A-Z0-9]{4}-[A-Z0-9]{4}-[A-Z0-9]{4}", existing):
        return existing
    alphabet = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789"
    part = lambda: "".join(alphabet[secrets.randbelow(len(alphabet))] for _ in range(4))
    code = f"{part()}-{part()}-{part()}"
    set_setting(conn, k, code)
    return code


def user_deposited_micro(conn, user_id):
    row = one(conn, "SELECT COALESCE(SUM(amount_micro),0) n FROM transactions WHERE user_id=? AND type='deposit'", (user_id,))
    return int(row["n"] or 0) if row else 0


def _ref_pct_value(conn):
    raw = str(setting(conn, "ref_pct", "10") or "10").strip().rstrip("%")
    try:
        val = float(raw)
    except ValueError:
        val = 10.0
    return max(0.0, min(100.0, val))


def _ref_pct_str(conn):
    val = _ref_pct_value(conn)
    if abs(val - round(val)) < 1e-9:
        return str(int(round(val)))
    return f"{val:.2f}".rstrip("0").rstrip(".")


_BOT_LINK_LOCK = threading.Lock()
_BOT_LINK_AT = 0.0


def _ensure_bot_link(tg=None):
    global _BOT_LINK, _BOT_LINK_AT
    if _BOT_LINK:
        return _BOT_LINK
    now_m = time.monotonic()
    if now_m - _BOT_LINK_AT < 60:
        return _BOT_LINK
    with _BOT_LINK_LOCK:
        if _BOT_LINK or (time.monotonic() - _BOT_LINK_AT < 60):
            return _BOT_LINK
        _BOT_LINK_AT = time.monotonic()
        tok = _BOT_TOKEN or (tg.token if tg else "")
        if tok:
            try:
                me = Telegram(tok).call("getMe", timeout=6)
                uname = str((me.get("result") or {}).get("username") or "").strip()
                if uname:
                    _BOT_LINK = f"https://t.me/{uname}"
            except Exception:
                pass
        return _BOT_LINK


def referral_stats(conn, user_id):
    day_start, day_end = bd_bounds()
    week_start, week_end, _ = _bd_window(7)
    total_refs = int(one(conn, "SELECT COUNT(*) n FROM users WHERE referred_by=?", (user_id,))["n"])
    today_refs = int(one(conn, "SELECT COUNT(*) n FROM users WHERE referred_by=? AND created_at>=? AND created_at<?", (user_id, day_start, day_end))["n"])
    week_refs = int(one(conn, "SELECT COUNT(*) n FROM users WHERE referred_by=? AND created_at>=? AND created_at<?", (user_id, week_start, week_end))["n"])
    total_comm = int(one(conn, "SELECT COALESCE(SUM(amount_micro),0) n FROM transactions WHERE user_id=? AND type='referral'", (user_id,))["n"])
    today_comm = int(one(conn, "SELECT COALESCE(SUM(amount_micro),0) n FROM transactions WHERE user_id=? AND type='referral' AND created_at>=? AND created_at<?", (user_id, day_start, day_end))["n"])
    week_comm = int(one(conn, "SELECT COALESCE(SUM(amount_micro),0) n FROM transactions WHERE user_id=? AND type='referral' AND created_at>=? AND created_at<?", (user_id, week_start, week_end))["n"])
    return {
        "total_refs": total_refs,
        "today_refs": today_refs,
        "week_refs": week_refs,
        "total_comm": total_comm,
        "today_comm": today_comm,
        "week_comm": week_comm,
    }


def referral_view(conn, user, tg=None):
    try:
        tk_rate = float(setting(conn, "tk_rate", "125") or 125)
    except ValueError:
        tk_rate = 125.0
    pct_str = _ref_pct_str(conn)
    rs = referral_stats(conn, user["id"])
    base_link = _ensure_bot_link(tg)
    ref_link = f"{base_link}?start=ref_{user['telegram_id']}" if base_link else f"/start ref_{user['telegram_id']}"
    note = (setting(conn, "referral", "") or "").strip()
    note_block = f"\n\n{emo('pin')} {esc(note)}" if note else ""
    text = (
        f"{emo('people')}  <b>REFER &amp; EARN</b>\n"
        "───────────────────\n"
        f"{emo('gem')} <b>Commission:</b> <b>{esc(pct_str)}%</b> per valid OTP\n"
        f"{emo('people')} <b>Total Referrals:</b> <b>{format_count(rs['total_refs'])} users</b> (Today: <b>{format_count(rs['today_refs'])}</b>)\n"
        f"{emo('bag')} <b>Referral Earnings:</b> <b>{format_usd(rs['total_comm'])}</b> ({_format_tk(rs['total_comm'], tk_rate)} TK)\n"
        "───────────────────\n"
        f"{emo('link')} <b>Your Invite Link:</b>\n<code>{esc(ref_link)}</code>\n"
        "<i>Invite friends with your link and earn instant commission every time they receive an OTP.</i>"
        f"{note_block}"
    )
    rows = []
    if ref_link.startswith("https://"):
        share_url = f"https://t.me/share/url?url={urllib.parse.quote(ref_link, safe='')}"
        rows.append([
            {"text": _smallcaps("Copy Link"), "copy_text": {"text": ref_link}, "icon_custom_emoji_id": ICONS["copy"][0], "style": "success"},
            {"text": _smallcaps("Share Link"), "url": share_url, "icon_custom_emoji_id": ICONS["share"][0], "style": "primary"},
        ])
    rows.append([btn("Refresh", "u:ref", "primary", "sync"), btn("← My Account", "u:acct", "danger", "cross")])
    return text, inline(rows)


def admin_referral_view(conn):
    ref_on = setting(conn, "ref_on", "1") == "1"
    pct_str = _ref_pct_str(conn)
    total_refs = int(one(conn, "SELECT COUNT(*) n FROM users WHERE referred_by IS NOT NULL")["n"])
    total_paid = int(one(conn, "SELECT COALESCE(SUM(amount_micro),0) n FROM transactions WHERE type='referral'")["n"])
    note = (setting(conn, "referral", "") or "").strip()
    text = (
        f"{emo('people')}  <b>Referral Commission Control</b>\n"
        "┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
        f"Status: <b>{'ON' if ref_on else 'OFF'}</b>\n"
        f"Commission: <b>{esc(pct_str)}%</b> per valid OTP\n"
        f"Referred Users: <b>{format_count(total_refs)}</b>\n"
        f"Commission Paid: <b>{format_usd(total_paid)}</b>\n"
        f"Custom Note: {esc(note) if note else '—'}"
    )
    kb = inline([
        [btn("Turn OFF" if ref_on else "Turn ON", "a:reftog", "danger" if ref_on else "success", "ok")],
        [btn(f"Set Commission ({pct_str}%)", "a:refpct", "primary", "cash"), btn("Edit Note", "a:refnote", "primary", "pen")],
        [btn("« Settings", "a:set", "primary", "gear"), btn("← Admin", "a:home", "danger", "cross")],
    ])
    return text, kb


def my_account_view(conn, user):
    s = user_stats(conn, user["id"])
    try:
        tk_rate = float(setting(conn, "tk_rate", "125") or 125)
    except ValueError:
        tk_rate = 125.0
    bal_micro = int(s["balance_micro"] or 0)
    earn_str = _earn_per_otp(conn)
    bal_line = f"{_format_usdt(bal_micro)} USDT / {_format_tk(bal_micro, tk_rate)} TK"
    text = (
        f"{emo('top')}  <b>MY ACCOUNT</b>\n\n"
        f"{emo('id')} UID: <code>{esc(user['telegram_id'])}</code>\n"
        f"{emo('cal')} Today's OTPs: <b>{format_count(s['today_sms'])}</b>\n"
        f"{emo('cash')} Earn Per OTP : <b>{esc(earn_str)}</b>\n"
        f"{emo('wallet')} <b>Balance: {esc(bal_line)}</b>"
    )
    wd_btn = btn("Withdraw", "u:wd", "success", "bag")
    if setting(conn, "ref_on", "1") == "1":
        ref_btn = btn("Refer & Earn", "u:ref", "primary", "people")
        return text, inline([[wd_btn, ref_btn]])
    return text, inline([[wd_btn]])


wallet_view = my_account_view


def pay_methods_view(conn, user):
    saved = pay_map(conn, user["id"])
    accounts = "\n".join(_pay_line(kind, title, icon, saved.get(kind)) for kind, title, icon in PAYS)
    text = (
        f"{emo('wallet')}  <b>{_bold_sans('Payment Methods')}</b>\n"
        "┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
        f"{accounts}"
    )
    bk, ng, bn = PAYS
    rows = [
        [
            btn(bk[1], f"u:pay:{bk[0]}", "success" if saved.get(bk[0]) else "primary", bk[2]),
            btn(ng[1], f"u:pay:{ng[0]}", "success" if saved.get(ng[0]) else "primary", ng[2]),
        ],
        [btn(bn[1], f"u:pay:{bn[0]}", "success" if saved.get(bn[0]) else "primary", bn[2])],
        [btn("← Withdraw", "u:wd", "success", "cash"), btn("← My Account", "u:acct", "danger", "cross")],
    ]
    return text, inline(rows)


_BOARD_CACHE = {}
_CACHE_LOCK = threading.Lock()


def _cached(key, ttl, build):
    now_ts = time.time()
    with _CACHE_LOCK:
        hit = _BOARD_CACHE.get(key)
        if hit and now_ts - hit[0] < ttl:
            return hit[1]
    value = build()
    with _CACHE_LOCK:
        _BOARD_CACHE[key] = (now_ts, value)
    return value


def top_view(conn, scope):
    scope = scope if scope in {"day", "week", "all"} else "all"
    return _cached(f"top:{scope}:{bd_day()}", 15, lambda: _top_board(conn, scope))


def _bd_window(days):
    end = datetime.now(BD).replace(hour=0, minute=0, second=0, microsecond=0) + timedelta(days=1)
    start = end - timedelta(days=days)
    fmt = "%Y-%m-%dT%H:%M:%SZ"
    return start.astimezone(timezone.utc).strftime(fmt), end.astimezone(timezone.utc).strftime(fmt), start.strftime("%Y-%m-%d")


def _top_rows(conn, scope):
    if scope in {"day", "week"}:
        start, end, _day = _bd_window(1 if scope == "day" else 7)
        earned = "COALESCE((SELECT SUM(amount_micro) FROM transactions t WHERE t.user_id=u.id AND t.type='earning' AND COALESCE(t.note,'')!='imported balance' AND t.created_at>=? AND t.created_at<?),0)"
        otps = "COALESCE((SELECT COUNT(*) FROM otp_mail m WHERE m.user_id=u.id AND m.created_at>=? AND m.created_at<?),0)"
        params = (start, end, start, end)
    else:
        earned = "COALESCE((SELECT SUM(amount_micro) FROM transactions t WHERE t.user_id=u.id AND t.type='earning'),0)"
        otps = (
            "COALESCE((SELECT SUM(valid_count) FROM sms_traffic s WHERE s.user_id=u.id),0)"
            " + COALESCE((SELECT COUNT(*) FROM otp_mail m WHERE m.user_id=u.id),0)"
        )
        params = ()
    return conn.execute(
        f"""
        SELECT username, first_name, earned, otps FROM (
            SELECT u.username, u.first_name, {earned} earned, {otps} otps
            FROM users u
        ) WHERE otps > 0 ORDER BY otps DESC LIMIT 10
        """,
        params,
    ).fetchall()


def _top_board(conn, scope):
    titles = {"day": "TODAY", "week": "LAST 7 DAYS", "all": "ALL-TIME"}
    rows = _top_rows(conn, scope)
    lines = [
        f"{emo('crown')} <b>{_bold_sans('PREMIUM LEADERBOARD')}</b> {emo('crown')}",
        "┈┈┈┈┈┈┈┈┈┈┈┈┈",
        "",
        f"{emo('live')} <i>{_smallcaps('Top 10 most active users with the most OTPs')}</i>",
        "",
    ]
    if not rows:
        lines.append(f"<i>{_smallcaps('No active user data for this period yet.')}</i>")
        lines.append("")
    for i, row in enumerate(rows, 1):
        raw_name = _top_name(row)
        mark = ("crown", "trophy", "medal")[i - 1] if i <= 3 else "top"
        lines.append(f"{emo(mark)} <b>{_smallcaps(f'Rank {i}')}: {esc(raw_name)}</b>")
        lines.append(f"└── {emo('key')} <b>{format_count(row['otps'])} {_smallcaps('OTPs')}</b> | {emo('cash')} <b>{format_usd(row['earned'])}</b>")
        lines.append("")
    lines.append("┈┈┈┈┈┈┈┈┈┈┈┈┈")
    lines.append(f"{emo('cal')} <b>{_smallcaps('Period')}: {_bold_sans(titles.get(scope, 'ALL-TIME'))}</b>")
    lines.append(f"{emo('sync')} <i>{_smallcaps('Updated just now')}</i>")
    buttons = [
        [
            btn("Today", "u:top:day", "success" if scope == "day" else "primary", "cal"),
            btn("All-Time", "u:top:all", "success" if scope == "all" else "primary", "crown"),
        ],
        [btn("Last 7 Days", "u:top:week", "success" if scope == "week" else "primary", "cal")],
        [btn("Back", "u:home", "danger", "cross")],
    ]
    return "\n".join(lines), inline(buttons)


def _top_name(row):
    first = " ".join(str(row["first_name"] or "").split())
    user = str(row["username"] or "").strip().lstrip("@")
    digits = re.sub(r"\D", "", first)
    phone_like = bool(first) and len(digits) >= 8 and len(digits) >= len(first) - 3
    if first and not phone_like:
        name = first
    elif user:
        name = "@" + user
    else:
        name = first or "Member"
    if len(name) > 28:
        name = name[:27] + "…"
    return name


def live_cut():
    return (datetime.now(timezone.utc) - timedelta(minutes=15)).strftime("%Y-%m-%dT%H:%M:%SZ")


def stock_apps(conn):
    def build():
        return conn.execute(
        f"""
        SELECT a.id, a.name, a.slug, a.icon, COUNT(n.id) stock
        FROM applications a
        JOIN countries c ON c.application_id=a.id AND c.is_active=1
        JOIN numbers n ON n.country_id=c.id AND {_fresh_clause("n")}
          AND (
            (COALESCE(c.prefix,'') != '' AND n.phone LIKE c.prefix || '%')
            OR (COALESCE(c.prefix,'') = '' AND (COALESCE(c.dial,'') = '' OR n.phone LIKE c.dial || '%'))
          )
        WHERE a.is_active=1
        GROUP BY a.id
        HAVING stock>0
        ORDER BY stock DESC, a.name
        """,
            (_used_cutoff(),),
        ).fetchall()
    return _cached("stock:apps", 8, build)


def stock_countries(conn, app_id):
    def build():
        return conn.execute(
        f"""
        SELECT c.*, COUNT(n.id) stock
        FROM countries c
        JOIN numbers n ON n.country_id=c.id AND {_fresh_clause("n")}
          AND (
            (COALESCE(c.prefix,'') != '' AND n.phone LIKE c.prefix || '%')
            OR (COALESCE(c.prefix,'') = '' AND (COALESCE(c.dial,'') = '' OR n.phone LIKE c.dial || '%'))
          )
        WHERE c.application_id=? AND c.is_active=1
        GROUP BY c.id
        HAVING stock>0
        ORDER BY c.name
        """,
            (_used_cutoff(), app_id),
        ).fetchall()
    return _cached(f"stock:c:{int(app_id)}", 8, build)


def _heat_style(count, peers):
    if not peers:
        return "primary"
    top, low = max(peers), min(peers)
    if top <= 0:
        return "primary"
    if top == low:
        return "success"
    if count > 0 and count >= (top + low) / 2:
        return "success"
    return "primary"


def _recent_heat(conn):
    by_svc, by_ctry = {}, {}
    for row in conn.execute(
        "SELECT service, country, COUNT(*) n FROM otp_flow WHERE created_at>=? GROUP BY service, country",
        (live_cut(),),
    ):
        count = int(row["n"] or 0)
        service = _canon_service(row["service"]).casefold()
        country = str(row["country"] or "").strip().casefold()
        by_svc[service] = by_svc.get(service, 0) + count
        if country and country != "unknown":
            by_ctry[country] = by_ctry.get(country, 0) + count
    return by_svc, by_ctry


def service_board(conn):
    rows = stock_apps(conn)
    if not rows:
        return "Nothing in stock right now.\n\nCheck back in a minute.", inline([[btn("Cancel", "u:home", "danger", "cross")]])
    by_svc, _by_ctry = _recent_heat(conn)
    rows = sorted(rows, key=lambda row: (-by_svc.get(str(row["name"]).casefold(), 0), str(row["name"]).lower()))
    heats = [by_svc.get(str(row["name"]).casefold(), 0) for row in rows]
    buttons = []
    for row in rows:
        heat = by_svc.get(str(row["name"]).casefold(), 0)
        button = app_btn(row["name"], f"u:svc:{row['id']}", row["slug"], _heat_style(heat, heats))
        if str(row["icon"]).isdigit():
            button["icon_custom_emoji_id"] = str(row["icon"])
        buttons.append([button])
    buttons.append([btn("Cancel", "u:home", "danger", "cross")])
    return f"{emo('globe')} <b>{_bold_sans('Select a service')}</b> {emo('down')}", inline(buttons)


def country_pick(conn, app_id):
    app = one(conn, "SELECT id FROM applications WHERE id=? AND is_active=1", (app_id,))
    rows = stock_countries(conn, app_id) if app else []
    back_btn = btn("« Back To Services", "u:apps", "danger", "cross")
    if not rows:
        return "No countries under this service anymore.", inline([[back_btn]])
    _by_svc, by_ctry = _recent_heat(conn)
    rows = sorted(rows, key=lambda row: (-by_ctry.get(str(row["name"]).casefold(), 0), str(row["name"]).lower()))
    cards = []
    for idx, row in enumerate(rows):
        name = str(row["name"] or "").strip()
        stock = str(int(row["stock"] or 0))
        icon = str(row["icon"] or "").strip()
        style = "success" if idx == 0 else "primary"
        _iso, fb_flag = _iso_flag(row["dial"] or row["prefix"] or "", name)
        flag_fb = "🌍" if fb_flag == "🏳️" else fb_flag
        btn_icon = _flag_id(icon, flag_fb)
        if btn_icon:
            btn_item = {
                "text": f"{name} ({stock})",
                "callback_data": f"u:cty:{row['id']}",
                "icon_custom_emoji_id": btn_icon,
                "style": style,
            }
        else:
            pair = _FLAG_PAIR.search(icon)
            flag = pair.group(0) if pair else flag_fb
            btn_item = {
                "text": f"{flag} {name} ({stock})",
                "callback_data": f"u:cty:{row['id']}",
                "style": style,
            }
        cards.append(btn_item)
    buttons = [cards[i:i + 2] for i in range(0, len(cards), 2)]
    buttons.append([back_btn])
    return f"{emo('globe')} Select a country:", inline(buttons)


_CALLING_CODES = tuple(sorted({
    "1", "7", "20", "27", "30", "31", "32", "33", "34", "36", "39", "40", "41", "43", "44", "45", "46", "47", "48", "49",
    "51", "52", "53", "54", "55", "56", "57", "58", "60", "61", "62", "63", "64", "65", "66", "81", "82", "84", "86",
    "90", "91", "92", "93", "94", "95", "98", "211", "212", "213", "216", "218", "220", "221", "222", "223", "224",
    "225", "226", "227", "228", "229", "230", "231", "232", "233", "234", "235", "236", "237", "238", "239", "240",
    "241", "242", "243", "244", "245", "246", "248", "249", "250", "251", "252", "253", "254", "255", "256", "257",
    "258", "260", "261", "262", "263", "264", "265", "266", "267", "268", "269", "290", "291", "297", "298", "299",
    "350", "351", "352", "353", "354", "355", "356", "357", "358", "359", "370", "371", "372", "373", "374", "375",
    "376", "377", "378", "380", "381", "382", "385", "386", "387", "389", "420", "421", "423", "500", "501", "502",
    "503", "504", "505", "506", "507", "508", "509", "590", "591", "592", "593", "594", "595", "596", "597", "598",
    "599", "670", "672", "673", "674", "675", "676", "677", "678", "679", "680", "681", "682", "683", "685", "686",
    "687", "688", "689", "690", "691", "692", "850", "852", "853", "855", "856", "880", "886", "960", "961", "962",
    "963", "964", "965", "966", "967", "968", "970", "971", "972", "973", "974", "975", "976", "977", "992", "993",
    "994", "995", "996", "998",
}, key=len, reverse=True))


def _shown_phone(phone, dial, hide):
    digits = re.sub(r"\D", "", phone or "")
    if not digits:
        return phone or ""
    if not hide:
        return "+" + digits
    code = re.sub(r"\D", "", str(dial or ""))
    if code and digits.startswith(code) and len(digits) - len(code) >= 6:
        return digits[len(code):]
    for prefix in _CALLING_CODES:
        if digits.startswith(prefix) and len(digits) - len(prefix) >= 6:
            return digits[len(prefix):]
    return digits


def _drop_stock_cache():
    for key in list(_BOARD_CACHE):
        if str(key).startswith("stock:"):
            _BOARD_CACHE.pop(key, None)


def _mark_number_used(conn, phone, country_id=None, app_name=""):
    phone = re.sub(r"\D", "", phone or "")
    if not phone:
        return
    app_id = 0
    if country_id:
        country = one(conn, "SELECT application_id FROM countries WHERE id=?", (country_id,))
        app_id = int(country["application_id"]) if country else 0
    if not app_id and app_name:
        row = one(conn, "SELECT id FROM applications WHERE lower(name)=lower(?)", (app_name,))
        app_id = int(row["id"]) if row else 0
    if not app_id:
        return
    conn.execute(
        "UPDATE numbers SET is_active=0, used_at=? WHERE application_id=? AND phone=?",
        (now(), app_id, phone),
    )
    _drop_stock_cache()


def _renew_fresh(conn, country_id, prefix, need):
    """Only activate numbers that have never been given to any user."""
    cutoff = _used_cutoff()
    fresh = _fresh_clause("numbers")
    if prefix:
        have = int(one(
            conn,
            f"SELECT COUNT(*) n FROM numbers WHERE country_id=? AND is_active=1 AND {fresh} AND phone LIKE ?",
            (country_id, cutoff, prefix + "%"),
        )["n"])
    else:
        have = int(one(
            conn,
            f"SELECT COUNT(*) n FROM numbers WHERE country_id=? AND is_active=1 AND {fresh}",
            (country_id, cutoff),
        )["n"])
    gap = int(need) - have
    if gap <= 0:
        return
    if prefix:
        rows = conn.execute(
            """
            SELECT id FROM numbers
            WHERE country_id=? AND is_active=0 AND COALESCE(held,0)=0 AND COALESCE(used_at,'')=''
              AND phone LIKE ?
              AND NOT EXISTS (SELECT 1 FROM otp_hold h WHERE h.phone=numbers.phone)
              AND NOT EXISTS (SELECT 1 FROM otp_log l WHERE l.phone=numbers.phone)
            ORDER BY id
            LIMIT ?
            """,
            (country_id, prefix + "%", gap),
        ).fetchall()
    else:
        rows = conn.execute(
            """
            SELECT id FROM numbers
            WHERE country_id=? AND is_active=0 AND COALESCE(held,0)=0 AND COALESCE(used_at,'')=''
              AND NOT EXISTS (SELECT 1 FROM otp_hold h WHERE h.phone=numbers.phone)
              AND NOT EXISTS (SELECT 1 FROM otp_log l WHERE l.phone=numbers.phone)
            ORDER BY id
            LIMIT ?
            """,
            (country_id, gap),
        ).fetchall()
    if not rows:
        return
    marks = ",".join("?" for _ in rows)
    conn.execute(f"UPDATE numbers SET is_active=1 WHERE id IN ({marks})", [row["id"] for row in rows])


def draw_numbers(conn, country_id, take=1):
    take = max(1, min(20, int(take or 1)))
    conn.execute("BEGIN IMMEDIATE")
    try:
        country = one(conn, "SELECT prefix, dial FROM countries WHERE id=?", (country_id,))
        prefix = re.sub(r"\D", "", str((country["prefix"] if country else "") or ""))
        dial = re.sub(r"\D", "", str((country["dial"] if country else "") or ""))
        prefix = prefix or dial
        _renew_fresh(conn, country_id, prefix, take)
        cutoff = _used_cutoff()
        fresh = _fresh_clause("numbers")
        if prefix:
            rows = conn.execute(
                f"""
                SELECT id, phone FROM numbers
                WHERE country_id=? AND is_active=1 AND {fresh} AND phone LIKE ?
                ORDER BY id LIMIT ?
                """,
                (country_id, cutoff, prefix + "%", take),
            ).fetchall()
        else:
            rows = conn.execute(
                f"""
                SELECT id, phone FROM numbers
                WHERE country_id=? AND is_active=1 AND {fresh}
                ORDER BY id LIMIT ?
                """,
                (country_id, cutoff, take),
            ).fetchall()
        phones = []
        if rows:
            marks = ",".join("?" for _ in rows)
            conn.execute(f"UPDATE numbers SET is_active=0, used_at=? WHERE id IN ({marks})", [now(), *[row["id"] for row in rows]])
            phones = [row["phone"] for row in rows]
        conn.execute("COMMIT")
        _drop_stock_cache()
        return phones
    except Exception:
        conn.execute("ROLLBACK")
        raise


def assign_board(conn, user, country_id):
    country = one(
        conn,
        """
        SELECT c.*, a.name app_name, a.slug, a.icon app_icon
        FROM countries c JOIN applications a ON a.id=c.application_id
        WHERE c.id=? AND c.is_active=1 AND a.is_active=1
        """,
        (country_id,),
    )
    if not country:
        return None
    raw = setting(conn, f"draw:{user['id']}", "")
    try:
        saved = json.loads(raw) if raw else {}
    except json.JSONDecodeError:
        saved = {}
    if int(saved.get("country") or 0) != int(country_id):
        return None
    max_take = max(1, min(20, int((country["draw_count"] if "draw_count" in country.keys() else 20) or 20)))
    phones = [str(p) for p in saved.get("phones") or [] if str(p).isdigit()][:max_take]
    if not phones:
        return None
    hide = setting(conn, f"cc:{user['id']}", "0") == "1" or not country["show_cc"]
    flag = "🏳️"
    if str(country["app_icon"]).isdigit():
        _aid, fb = APPS.get(country["slug"] or "", APPS["other"])
        logo = sticker(country["app_icon"], fb)
    else:
        logo = app_emo(country["slug"])
    iso, flag_emoji = _iso_flag(phones[0] if phones else "", country["name"])
    _saved_flag = str(country["icon"] or "")
    flag = _flag_mark(_saved_flag, flag_emoji)
    flag_btn = _flag_id(_saved_flag, flag_emoji)
    text = f"{flag} <b>{_bold_sans(iso)}</b>  {logo} <b>{_bold_sans('NUMBERS')}</b>"
    buttons = []
    for phone in phones:
        shown = _shown_phone(phone, country["dial"], hide)
        aid = flag_btn or ICONS["phone"][0]
        buttons.append([{"text": shown[:40], "copy_text": {"text": shown}, "icon_custom_emoji_id": aid, "style": "primary"}])
    buttons.append([btn("Show Country Code" if hide else "Hide Country Code", f"u:cc:{country_id}", "success" if hide else "primary", "key")])
    buttons.append([btn("Change Number", f"u:draw:{country_id}", "success", "sync")])
    buttons.append([btn("Change Service", "u:apps", "danger", "phone")])
    buttons.append([btn("Change Country", f"u:svc:{country['application_id']}", "primary", "sim")])
    group = setting(conn, "otp_group", "").strip()
    if group.startswith("https://"):
        buttons.append([{"text": _smallcaps("OTP Group"), "url": group, "icon_custom_emoji_id": ICONS["mega"][0], "style": "success"}])
    marks = ",".join("?" for _ in phones)
    mail = conn.execute(
        f"SELECT otp, service, created_at FROM otp_mail WHERE user_id=? AND phone IN ({marks}) ORDER BY id DESC LIMIT 10",
        [user["id"], *[re.sub(r"\D", "", phone) for phone in phones]],
    ).fetchall()
    if mail:
        text += f"\n\n{emo('mail')}  <b>Inbox</b>"
        for row in mail:
            text += f"\n{emo('key')} <code>{esc(row['otp'])}</code>"
    return text, inline(buttons)


def give_numbers(conn, tg, user, country_id):
    wait = int(setting(conn, "timer_sec", "0") or 0)
    last = int(setting(conn, f"gap:{user['id']}", "0") or 0)
    if wait > 0 and str(user["telegram_id"]) != OWNER_ID:
        left = wait - (int(time.time()) - last)
        if left > 0:
            raise ValueError(f"Wait {left}s before the next numbers.")
    exempt = str(user["telegram_id"]) == _ADMIN_ID
    block_on, block_limit = dry_rule(conn)
    if block_on and not exempt and taken_since_otp(conn, user["id"]) >= block_limit:
        conn.execute("UPDATE users SET status='blocked' WHERE id=?", (user["id"],))
        raise ValueError(f"{block_limit} numbers taken with no OTP. Your account is blocked.")
    country = one(
        conn,
        "SELECT c.id, c.name, c.dial, c.rate_micro, c.draw_count, a.name app_name FROM countries c JOIN applications a ON a.id=c.application_id WHERE c.id=?",
        (country_id,),
    )
    take = max(1, min(20, int((country["draw_count"] if country and "draw_count" in country.keys() else 1) or 1)))
    phones = draw_numbers(conn, country_id, take)
    if not phones:
        raise ValueError("Out of stock.")
    stamp = now()
    src_map = {}
    if phones:
        marks = ",".join("?" for _ in phones)
        for nrow in conn.execute(f"SELECT phone, source_file FROM numbers WHERE country_id=? AND phone IN ({marks})", (country_id, *phones)):
            if nrow["source_file"]:
                src_map[nrow["phone"]] = nrow["source_file"]
    conn.executemany(
        "INSERT INTO otp_log(user_id, app_name, country_name, phone, source_file, created_at) VALUES(?,?,?,?,?,?)",
        [(user["id"], (country["app_name"] if country else ""), (country["name"] if country else ""), phone, src_map.get(phone, ""), stamp) for phone in phones],
    )
    if block_on and not exempt and taken_since_otp(conn, user["id"]) >= block_limit:
        conn.execute("UPDATE users SET status='blocked' WHERE id=?", (user["id"],))
    set_setting(conn, f"draw:{user['id']}", json.dumps({"country": int(country_id), "phones": phones}))
    set_setting(conn, f"gap:{user['id']}", str(int(time.time())))
    hold_numbers(conn, user, country, phones, source_map=src_map)
    _late_bind(conn, tg, user, phones)
    return assign_board(conn, user, country_id)


def dry_rule(conn):
    on = setting(conn, "dry_on", "0") == "1"
    try:
        limit = int(setting(conn, "dry_limit", "100") or 0)
    except ValueError:
        limit = 100
    if not 1 <= limit <= 10000:
        limit = 100
    return on, limit


def taken_since_otp(conn, user_id):
    mail = one(conn, "SELECT MAX(created_at) m FROM otp_mail WHERE user_id=?", (user_id,))
    mark = setting(conn, f"dry_from:{user_id}", "")
    since = max((mail["m"] if mail and mail["m"] else ""), mark or "")
    return int(one(conn, "SELECT COUNT(*) n FROM otp_log WHERE user_id=? AND created_at>?", (user_id, since))["n"])


def _vanish_rows(conn):
    raw = setting(conn, "vanish", "")
    try:
        rows = json.loads(raw) if raw else []
    except json.JSONDecodeError:
        rows = []
    return [row for row in rows if isinstance(row, dict)]


def arm_vanish(conn, chat_id, mid, user_id):
    rows = [row for row in _vanish_rows(conn) if int(row.get("uid") or 0) != int(user_id)]
    rows.append({"chat": int(chat_id), "mid": int(mid), "uid": int(user_id)})
    set_setting(conn, "vanish", json.dumps(rows[-40:]))


def drop_vanish(conn, chat_id, mid):
    existing = _vanish_rows(conn)
    if not existing:
        return
    rows = [
        row for row in existing
        if not (int(row.get("chat") or 0) == int(chat_id) and int(row.get("mid") or 0) == int(mid))
    ]
    if len(rows) != len(existing):
        set_setting(conn, "vanish", json.dumps(rows[-40:]))


def maybe_vanish(conn, tg):
    # Auto-delete of drawn number cards is disabled; keep rows only for Inbox card refresh.
    return


def _canon_service(service):
    key = re.sub(r"[^a-z0-9]", "", str(service or "").lower())
    known = {
        "paypal": "PayPal",
        "telegram": "Telegram",
        "maribank": "MariBank",
        "uber": "Uber",
        "discord": "Discord",
        "bolt": "Bolt",
        "facebook": "Facebook",
        "whatsapp": "WhatsApp",
        "google": "Google",
        "instagram": "Instagram",
    }
    if key in known:
        return known[key]
    text = re.sub(r"\s+", " ", str(service or "")).strip()
    if not text or text.isdigit():
        return "OTP"
    return text[:32]


_APP_WORDS = (
    "whatsapp", "paypal", "telegram", "facebook", "instagram", "discord",
    "maribank", "uber", "bolt", "google", "tiktok", "signal", "imo", "microsoft",
)


def _app_in_text(body):
    blob = re.sub(r"[^a-z0-9]", "", str(body or "").lower())
    for word in _APP_WORDS:
        if word in blob:
            return word
    return ""


def _flow_service(service, hold):
    text = _canon_service(service)
    app = _canon_service(hold["app_name"]) if hold else ""
    if text == "OTP":
        return app or "OTP"
    return text


def _is_uber(service="", body="", app_name=""):
    """Uber panel texts are not codes. The card still uses the OTP button."""
    named = _canon_service(_app_in_text(body))
    if named == "Uber":
        return True
    if named not in {"OTP"}:
        return False
    if _canon_service(service) == "Uber":
        return True
    if _canon_service(service) not in {"OTP"}:
        return False
    return _canon_service(app_name) == "Uber"


def _is_telegram(service="", body="", app_name=""):
    """SMS ZONE posts every panel OTP. Telegram is not skipped."""
    return False


def _face_code(service, body, app_name, otp):
    """Numeric or alphanumeric OTP stays; falls back to extracting from SMS body."""
    raw = str(otp or "").strip()
    code = re.sub(r"\D", "", raw)
    if 4 <= len(code) <= 8:
        return code
    if raw and raw.upper() not in {"N/A", "SMS"} and re.fullmatch(r"[A-Za-z0-9-]{4,12}", raw) and sum(c.isdigit() for c in raw) >= 2:
        return raw
    if body:
        got = extract_otp(body)
        if got:
            return got
    return "N/A"


def _panel_service(service, body="", hold=None):
    """App the panel SMS came from. A short-code sender is not PayPal."""
    text = _flow_service(service, hold)
    if text != "OTP":
        return text
    found = _app_in_text(body)
    if found:
        return _canon_service(found)
    return "OTP"


def _flow_digits(phone):
    digits = re.sub(r"\D", "", phone or "")
    if digits.startswith("00") and len(digits) > 10:
        digits = digits[2:]
    return digits


def _flow_country(conn, phone, hold):
    if hold and str(hold["country_name"] or "").strip():
        return str(hold["country_name"]).strip()[:40]
    digits = _flow_digits(phone)
    row = one(
        conn,
        "SELECT country_name FROM otp_log WHERE phone=? AND trim(country_name)!='' ORDER BY id DESC LIMIT 1",
        (digits or str(phone or ""),),
    )
    if row:
        return str(row["country_name"]).strip()[:40]
    best, best_len = "", 0
    for item in conn.execute("SELECT name, dial, prefix FROM countries"):
        for raw in (item["prefix"], item["dial"]):
            code = re.sub(r"\D", "", str(raw or ""))
            if code and digits.startswith(code) and len(code) > best_len:
                best, best_len = str(item["name"] or ""), len(code)
    if best:
        return best[:40]
    if len(digits) >= 9:
        tail = digits[-9:]
        found = conn.execute(
            """
            SELECT DISTINCT c.name
            FROM numbers n JOIN countries c ON c.id=n.country_id
            WHERE n.phone=? OR n.phone LIKE ?
            LIMIT 4
            """,
            (digits, "%" + tail),
        ).fetchall()
        names = []
        for item in found:
            name = str(item["name"] or "").strip()
            if name and name not in names:
                names.append(name)
        if len(names) == 1:
            return names[0][:40]
    return "Unknown"


def _note_flow(conn, key, service, country, stamp=None):
    conn.execute(
        "INSERT OR IGNORE INTO otp_flow(key,service,country,created_at) VALUES(?,?,?,?)",
        (key, service or "OTP", country or "Unknown", stamp or now()),
    )
    conn.execute(
        "DELETE FROM otp_flow WHERE created_at<?",
        ((datetime.now(timezone.utc) - timedelta(hours=6)).strftime("%Y-%m-%dT%H:%M:%SZ"),),
    )


def _note_live(conn, phone, service, country, otp="", stamp=None, body=""):
    """One live hit per panel message, so several OTPs on one number all count."""
    when = stamp or now()
    mark = hashlib.sha256(f"{phone}|{otp}|{body}".encode()).hexdigest()[:16]
    _note_flow(conn, f"live:{phone}:{mark}", service, country, when)


def _ensure_flow(conn):
    if setting(conn, "flow_fill") == "1":
        return
    conn.execute(
        """
        INSERT OR IGNORE INTO otp_flow(key, service, country, created_at)
        SELECT 'm' || id,
               CASE WHEN trim(service)='' THEN 'Paypal' ELSE substr(trim(service),1,32) END,
               COALESCE((SELECT country_name FROM otp_log l WHERE l.phone=otp_mail.phone AND trim(country_name)!='' ORDER BY l.id DESC LIMIT 1), 'Unknown'),
               created_at
        FROM otp_mail
        WHERE created_at>=?
        """,
        (live_cut(),),
    )
    set_setting(conn, "flow_fill", "1")


def live_view(conn, user_id=None):
    _ensure_flow(conn)
    rows = conn.execute(
        """
        SELECT service, country, COUNT(*) n
        FROM otp_flow
        WHERE created_at>=?
        GROUP BY service, country
        ORDER BY n DESC
        """,
        (live_cut(),),
    ).fetchall()
    grouped = {}
    for row in rows:
        name = _canon_service(row["service"])
        country = row["country"] or "Unknown"
        bucket = grouped.setdefault(name, {})
        bucket[country] = bucket.get(country, 0) + int(row["n"] or 0)
    services = sorted(
        ((name, sorted(pairs.items(), key=lambda item: item[1], reverse=True)) for name, pairs in grouped.items()),
        key=lambda item: sum(count for _, count in item[1]),
        reverse=True,
    )
    total = sum(count for _, pairs in services for _, count in pairs)
    routes = sum(len(pairs) for _, pairs in services)
    flags = {
        str(row["name"] or "").casefold(): row["icon"]
        for row in conn.execute("SELECT name, icon FROM countries")
    }
    apps = {
        str(row["name"] or "").casefold(): row
        for row in conn.execute("SELECT name, slug, icon FROM applications")
    }
    lines = [
        f"{emo('live')} <b>REAL-TIME TRAFFIC REPORT</b>",
        "───────────────────",
        f"{emo('rocket')} <b>LAST 15 MINUTES (HOT TRAFFIC):</b>",
        "",
    ]
    if total <= 0:
        lines.extend([
            "<i>No OTP activity in the last 15 minutes.</i>",
            "",
        ])
    else:
        for name, pairs in services[:8]:
            app = apps.get(name.casefold())
            slug = (app["slug"] if app and app["slug"] else "") or re.sub(r"[^a-z0-9]", "", name.lower())
            if slug not in APPS:
                for key in APPS:
                    if key != "other" and key in slug:
                        slug = key
                        break
            if app and str(app["icon"]).isdigit():
                _aid, fb = APPS.get(slug, APPS["other"])
                mark = sticker(app["icon"], fb)
            else:
                mark = app_emo(slug)
            lines.append(f"{mark} <b>{esc(name)}</b>")
            shown = pairs[:6]
            for i, (country, count) in enumerate(shown):
                icon = str(flags.get(country.casefold(), "") or "").strip()
                _iso, fb_flag = _iso_flag("", country)
                if fb_flag == "🏳️":
                    fb_flag = "🌍"
                flag = _flag_mark(icon, fb_flag)
                branch = "└─" if i == len(shown) - 1 else "├─"
                otp_unit = "OTP" if count == 1 else "OTPs"
                lines.append(f"{branch} {flag} {esc(country)} <b>[{format_count(count)} {otp_unit}]</b>")
            lines.append("")
        if len(services) > 8:
            lines.append(f"<i>+ {len(services) - 8} more services</i>")
            lines.append("")
    lines.extend([
        "───────────────────",
        f"{emo('clock')} <i>Updated Just Now (Showing Real-Time OTP Volume)</i>",
    ])
    refresh = "u:live" if user_id is not None else "a:live"
    channel = setting(conn, "channel", "").strip() or setting(conn, "traffic_link", "").strip()
    group = setting(conn, "otp_group", "").strip()
    buttons = []
    if user_id is None:
        buttons.append([btn("Excel", "a:xlive", "success", "chart")])
    buttons.append([{"text": _smallcaps("Refresh"), "callback_data": refresh, "icon_custom_emoji_id": ICONS["sync"][0]}])
    if channel.startswith("https://"):
        buttons.append([{"text": _smallcaps("Traffic Channel"), "url": channel, "icon_custom_emoji_id": ICONS["rocket"][0], "style": "primary"}])
    if group.startswith("https://"):
        buttons.append([{"text": _smallcaps("OTP Group"), "url": group, "icon_custom_emoji_id": ICONS["mega"][0], "style": "success"}])
    if user_id is None:
        buttons.append([btn("← Back", "a:close", "danger", "cross")])
    return "\n".join(lines), inline(buttons)


def _report_apps(conn, user_id, limit=8):
    merged = {}
    for row in conn.execute(
        """
        SELECT a.name, a.slug, a.icon, SUM(s.sms_count) sms, SUM(s.earning_micro) earned
        FROM sms_traffic s JOIN applications a ON a.id=s.application_id
        WHERE s.user_id=?
        GROUP BY a.id
        """,
        (user_id,),
    ):
        slot = merged.setdefault(str(row["name"]).casefold(), {"name": row["name"], "slug": row["slug"] or "", "icon": row["icon"] or "", "sms": 0, "earned": 0})
        slot["sms"] += int(row["sms"] or 0)
        slot["earned"] += int(row["earned"] or 0)
    for row in conn.execute(
        """
        SELECT service name, COUNT(*) sms
        FROM otp_mail WHERE user_id=? GROUP BY service
        """,
        (user_id,),
    ):
        name = _canon_service(row["name"])
        slot = merged.setdefault(name.casefold(), {"name": name, "slug": "", "icon": "", "sms": 0, "earned": 0})
        slot["name"] = name
        slot["sms"] += int(row["sms"] or 0)
    for row in conn.execute(
        """
        SELECT note name, COALESCE(SUM(amount_micro),0) earned
        FROM transactions
        WHERE user_id=? AND type='earning' AND idempotency_key LIKE 'otp:%'
        GROUP BY note
        """,
        (user_id,),
    ):
        name = _canon_service(row["name"])
        slot = merged.setdefault(name.casefold(), {"name": name, "slug": "", "icon": "", "sms": 0, "earned": 0})
        slot["earned"] += int(row["earned"] or 0)
    return sorted(merged.values(), key=lambda item: item["sms"], reverse=True)[:limit]


def _report_countries(conn, user_id, limit=8):
    merged = {}
    for row in conn.execute(
        """
        SELECT c.name, c.icon, SUM(s.sms_count) sms, SUM(s.earning_micro) earned
        FROM sms_traffic s JOIN countries c ON c.id=s.country_id
        WHERE s.user_id=? AND s.country_id IS NOT NULL
        GROUP BY c.id
        """,
        (user_id,),
    ):
        slot = merged.setdefault(str(row["name"]).casefold(), {"name": row["name"], "icon": row["icon"] or "", "sms": 0, "earned": 0})
        slot["sms"] += int(row["sms"] or 0)
        slot["earned"] += int(row["earned"] or 0)
    catalog = list(conn.execute("SELECT name, icon, dial FROM countries WHERE trim(dial)!=''"))
    for row in conn.execute("SELECT phone FROM otp_mail WHERE user_id=?", (user_id,)):
        phone = re.sub(r"\D", "", row["phone"] or "")
        best = None
        best_len = 0
        for country in catalog:
            dial = re.sub(r"\D", "", country["dial"] or "")
            if dial and phone.startswith(dial) and len(dial) > best_len:
                best = country
                best_len = len(dial)
        if not best:
            continue
        slot = merged.setdefault(str(best["name"]).casefold(), {"name": best["name"], "icon": best["icon"] or "", "sms": 0, "earned": 0})
        slot["sms"] += 1
    for row in conn.execute(
        """
        SELECT idempotency_key, amount_micro
        FROM transactions
        WHERE user_id=? AND type='earning' AND idempotency_key LIKE 'otp:%'
        """,
        (user_id,),
    ):
        parts = str(row["idempotency_key"] or "").split(":")
        phone = re.sub(r"\D", "", parts[1] if len(parts) > 1 else "")
        best = None
        best_len = 0
        for country in catalog:
            dial = re.sub(r"\D", "", country["dial"] or "")
            if dial and phone.startswith(dial) and len(dial) > best_len:
                best = country
                best_len = len(dial)
        if not best:
            continue
        slot = merged.setdefault(str(best["name"]).casefold(), {"name": best["name"], "icon": best["icon"] or "", "sms": 0, "earned": 0})
        slot["earned"] += int(row["amount_micro"] or 0)
    return sorted(merged.values(), key=lambda item: item["sms"], reverse=True)[:limit]


def _stat_rank(conn, user_id, scope):
    if scope == "day":
        start, end, day = _bd_window(1)
        sql = """
            SELECT u.id,
                   COALESCE((SELECT COUNT(*) FROM otp_mail m WHERE m.user_id=u.id AND m.created_at>=? AND m.created_at<?),0)
                   + COALESCE((SELECT SUM(sms_count) FROM sms_traffic s WHERE s.user_id=u.id AND s.traffic_date=? AND s.external_id NOT LIKE 'import-%'),0) otps
            FROM users u
        """
        rows = conn.execute(sql, (start, end, day)).fetchall()
    else:
        sql = """
            SELECT u.id,
                   COALESCE((SELECT COUNT(*) FROM otp_mail m WHERE m.user_id=u.id),0)
                   + COALESCE((SELECT SUM(valid_count) FROM sms_traffic s WHERE s.user_id=u.id),0) otps
            FROM users u
        """
        rows = conn.execute(sql).fetchall()
    mine = 0
    for r in rows:
        if int(r["id"]) == int(user_id):
            mine = int(r["otps"] or 0)
            break
    if mine <= 0:
        return None
    higher = sum(1 for r in rows if int(r["otps"] or 0) > mine)
    return higher + 1


def report_view(conn, user_id):
    user = one(conn, "SELECT * FROM users WHERE id=?", (user_id,))
    stats = user_stats(conn, user_id)
    full_name = " ".join(str((user["first_name"] if user else "") or (user["username"] if user else "") or (user["telegram_id"] if user else "") or "Member").split())
    uid = str((user["telegram_id"] if user else "") or user_id)
    day_start, day_end, _day_str = _bd_window(1)
    week_start, week_end, week_day_str = _bd_window(7)

    t_ord = int(one(conn, "SELECT COUNT(*) n FROM otp_log WHERE user_id=? AND created_at>=? AND created_at<?", (user_id, day_start, day_end))["n"])
    t_otp = int(stats["today_sms"] or 0)
    if t_ord == 0 and t_otp > 0:
        t_ord = t_otp
    t_rate = min(100.0, (t_otp / t_ord) * 100.0) if t_ord > 0 else 0.0
    t_earn = int(stats["today_earn"] or 0)

    w_ord = int(one(conn, "SELECT COUNT(*) n FROM otp_log WHERE user_id=? AND created_at>=? AND created_at<?", (user_id, week_start, week_end))["n"])
    w_otp = (
        int(one(conn, "SELECT COUNT(*) n FROM otp_mail WHERE user_id=? AND created_at>=? AND created_at<?", (user_id, week_start, week_end))["n"])
        + int(one(conn, "SELECT COALESCE(SUM(sms_count),0) n FROM sms_traffic WHERE user_id=? AND traffic_date>=? AND external_id NOT LIKE 'import-%'", (user_id, week_day_str))["n"])
    )
    if w_ord == 0 and w_otp > 0:
        w_ord = w_otp
    w_rate = min(100.0, (w_otp / w_ord) * 100.0) if w_ord > 0 else 0.0
    w_earn = int(one(conn, "SELECT COALESCE(SUM(amount_micro),0) n FROM transactions WHERE user_id=? AND type='earning' AND COALESCE(note,'')!='imported balance' AND created_at>=? AND created_at<?", (user_id, week_start, week_end))["n"])

    a_ord = (
        int(one(conn, "SELECT COUNT(*) n FROM otp_log WHERE user_id=?", (user_id,))["n"])
        + int(one(conn, "SELECT COALESCE(SUM(sms_count),0) n FROM sms_traffic WHERE user_id=?", (user_id,))["n"])
    )
    a_otp = int(stats["valid_count"] or 0)
    if a_ord == 0 and a_otp > 0:
        a_ord = a_otp
    a_rate = min(100.0, (a_otp / a_ord) * 100.0) if a_ord > 0 else 0.0
    a_earn = int(stats["total_earn"] or 0)

    t_rank = _stat_rank(conn, user_id, "day")
    a_rank = _stat_rank(conn, user_id, "all")
    rs = referral_stats(conn, user_id)
    t_rank_str = f"{emo('medal')} #{t_rank}" if t_rank else "Unranked"
    a_rank_str = f"{emo('medal')} #{a_rank}" if a_rank else "Unranked"
    gen_at = datetime.now(BD).strftime("%Y-%m-%d %H:%M:%S")
    fmt_usd = lambda m: f"{int(m or 0) / MICRO:.5f} $"

    lines = [
        f"{emo('live')} <b>PERSONAL STATISTICS REPORT</b> {emo('live')}",
        "───────────────────",
        f"{emo('green')} Name: <b>{esc(full_name)}</b>",
        f"{emo('id')} User ID: {esc(uid)}",
        f"{emo('crown')} Your Rank: <b>{t_rank_str}</b> (Today) | <b>{a_rank_str}</b> (All-Time)",
        f"{emo('clock')} Generated At: {gen_at}",
        "",
        f"{emo('cal')} <b>[ 1. TODAY'S STATS ]</b>",
        f"├── {emo('crown')} Today's Rank: <b>{t_rank_str}</b>",
        f"├── {emo('phone')} Numbers Ordered: <b>{t_ord} pcs</b>",
        f"├── {emo('key')} OTPs Received: <b>{t_otp} pcs</b>",
        f"├── {emo('live')} Success Rate: <b>{t_rate:.1f}%</b>",
        f"├── {emo('wallet')} OTP Earnings: <b>{fmt_usd(t_earn)}</b>",
        f"├── {emo('gift')} New Referrals: <b>{rs['today_refs']} users</b> ({fmt_usd(rs['today_comm'])})",
        f"└── {emo('bag')} Total Earned: <b>{fmt_usd(t_earn + rs['today_comm'])}</b>",
        "",
        f"{emo('spark')} <b>[ 2. LAST 7 DAYS ]</b>",
        f"├── {emo('phone')} Numbers Ordered: <b>{w_ord} pcs</b>",
        f"├── {emo('key')} OTPs Received: <b>{w_otp} pcs</b>",
        f"├── {emo('live')} Success Rate: <b>{w_rate:.1f}%</b>",
        f"├── {emo('wallet')} OTP Earnings: <b>{fmt_usd(w_earn)}</b>",
        f"├── {emo('gift')} New Referrals: <b>{rs['week_refs']} users</b> ({fmt_usd(rs['week_comm'])})",
        f"└── {emo('bag')} Total Earned: <b>{fmt_usd(w_earn + rs['week_comm'])}</b>",
        "",
        f"{emo('globe')} <b>[ 3. ALL-TIME STATS ]</b>",
        f"├── {emo('crown')} All-Time Rank: <b>{a_rank_str}</b>",
        f"├── {emo('phone')} Numbers Ordered: <b>{a_ord} pcs</b>",
        f"├── {emo('key')} OTPs Received: <b>{a_otp} pcs</b>",
        f"├── {emo('live')} Success Rate: <b>{a_rate:.1f}%</b>",
        f"├── {emo('wallet')} OTP Earnings: <b>{fmt_usd(a_earn)}</b>",
        f"├── {emo('gift')} Total Referrals: <b>{rs['total_refs']} users</b> ({fmt_usd(rs['total_comm'])})",
        f"└── {emo('bag')} Total Earned: <b>{fmt_usd(a_earn + rs['total_comm'])}</b>",
        "",
        "───────────────────",
        f"{emo('clock')} <i>Updated Just Now</i>",
    ]
    buttons = [
        [{"text": _smallcaps("Refresh"), "callback_data": "u:stats", "icon_custom_emoji_id": ICONS["sync"][0]}],
        [btn("Download Excel", "u:rfile", "success", "chart")],
    ]
    return "\n".join(lines), inline(buttons)


XLSX = "application/vnd.openxmlformats-officedocument.spreadsheetml.sheet"


def work_file(conn, user):
    stats = user_stats(conn, user["id"])
    apps = _report_apps(conn, user["id"], limit=50)
    countries = _report_countries(conn, user["id"], limit=50)
    rows = conn.execute(
        """
        SELECT s.created_at, a.name app_name, c.name country_name, s.sms_count, s.valid_count, s.rejected_count, s.earning_micro
        FROM sms_traffic s
        JOIN applications a ON a.id=s.application_id
        LEFT JOIN countries c ON c.id=s.country_id
        WHERE s.user_id=?
        ORDER BY s.id DESC LIMIT 1000
        """,
        (user["id"],),
    ).fetchall()
    summary = [
        ["Name", user["first_name"] or ""],
        ["Telegram", user["telegram_id"]],
        ["Today SMS", stats["today_sms"]],
        ["Today earned", format_usd(stats["today_earn"])],
        ["All SMS", stats["sms_count"]],
        ["Valid", stats["valid_count"]],
        ["Rejected", stats["rejected_count"]],
        ["Earned", format_usd(stats["total_earn"])],
        ["This month", format_usd(stats["month_earn"])],
    ]
    app_rows = [["Application", "SMS", "Earned"]]
    app_rows.extend([row["name"], row["sms"], format_usd(row["earned"])] for row in apps)
    country_rows = [["Country", "SMS", "Earned"]]
    country_rows.extend([row["name"], row["sms"], format_usd(row["earned"])] for row in countries)
    work_rows = [["Time", "Application", "Country", "SMS", "Valid", "Rejected", "Earned"]]
    work_rows.extend(
        [row["created_at"], row["app_name"], row["country_name"] or "", row["sms_count"], row["valid_count"], row["rejected_count"], format_usd(row["earning_micro"])]
        for row in rows
    )
    mail = conn.execute(
        "SELECT created_at, phone, service, otp FROM otp_mail WHERE user_id=? ORDER BY id DESC LIMIT 1000",
        (user["id"],),
    ).fetchall()
    catalog = list(conn.execute("SELECT name, dial FROM countries WHERE trim(dial)!=''"))
    paid = {}
    for row in conn.execute(
        "SELECT idempotency_key, amount_micro FROM transactions WHERE user_id=? AND type='earning' AND idempotency_key LIKE 'otp:%'",
        (user["id"],),
    ):
        parts = str(row["idempotency_key"] or "").split(":")
        if len(parts) < 3:
            continue
        paid[(re.sub(r"\D", "", parts[1]), parts[2])] = int(row["amount_micro"] or 0)
    otp_rows = [["Time", "Service", "Country", "Number", "OTP", "Earned"]]
    for row in mail:
        phone = _flow_digits(row["phone"])
        country, best_len = "", 0
        for item in catalog:
            dial = re.sub(r"\D", "", item["dial"] or "")
            if dial and phone.startswith(dial) and len(dial) > best_len:
                country, best_len = str(item["name"] or ""), len(dial)
        otp_rows.append([
            row["created_at"],
            row["service"] or "",
            country or "Unknown",
            phone,
            row["otp"] or "",
            format_usd(paid.get((phone, str(row["otp"] or "")), 0)),
        ])
    return "SMS-ZONE-work.xlsx", xlsx_bytes([
        ("Summary", summary),
        ("Applications", app_rows),
        ("Countries", country_rows),
        ("Work", work_rows),
        ("OTP", otp_rows),
    ])


def today_otp_file(conn, user):
    start, end = bd_bounds()
    rows = conn.execute(
        """
        SELECT created_at, app_name, country_name, phone
        FROM otp_log
        WHERE user_id=? AND created_at>=? AND created_at<?
        ORDER BY id
        """,
        (user["id"], start, end),
    ).fetchall()
    sheet = [["Time", "Application", "Country", "Number"]]
    sheet.extend([row["created_at"], row["app_name"], row["country_name"], row["phone"]] for row in rows)
    return f"SMS-ZONE-otp-{bd_day()}.xlsx", xlsx_bytes([("Today OTP", sheet)]), len(rows)


def pay_prompt(kind):
    meta = PAY_BY[kind]
    if kind == "binance":
        hint = "Send your Binance UID (6-12 digits), Pay email, or wallet address."
    else:
        hint = f"Send your {meta['title']} number.\n11 digits, starts with 01."
    return (
        f"{emo(meta['icon'])}  <b>{meta['title']}</b>\n"
        "┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
        f"{hint}"
    )


def pay_window(conn, user, kind):
    meta = PAY_BY[kind]
    val = pay_map(conn, user["id"]).get(kind)
    if val:
        body = f"<code>{esc(val)}</code>\nReady for payout"
        actions = [[btn("Update", f"u:paygo:{kind}", "primary", "pen"), btn("Remove", f"u:payx:{kind}", "danger", "cross")]]
    else:
        sample = "123456789" if kind == "binance" else "01712345678"
        body = f"Nothing saved yet\nExample  <b>{sample}</b>"
        actions = [[btn("Add", f"u:paygo:{kind}", "success", "plus")]]
    text = (
        f"{emo(meta['icon'])}  <b>{meta['title']}</b>\n"
        "┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
        f"{body}"
    )
    actions.append([btn("← Payment Methods", "u:pays", "primary", "wallet"), btn("← My Account", "u:acct", "danger", "cross")])
    return text, inline(actions)


def _next_trc_id(conn):
    best = 0
    for row in conn.execute("SELECT public_id FROM payouts WHERE public_id LIKE 'TRC-%'"):
        match = re.fullmatch(r"TRC-(\d+)", str(row["public_id"] or "").strip())
        if match:
            best = max(best, int(match.group(1)))
    return f"TRC-{best + 1}"


def request_payout(conn, user, amount, method, address, key):
    address = (address or "").strip()
    if method not in {meta["title"] for meta in PAY_BY.values()}:
        raise ValueError("Choose bKash, Nagad, or Binance.")
    if len(address) < 4:
        raise ValueError("Add that payment method first.")
    if setting(conn, "wd_on", "1") != "1":
        raise ValueError("Withdrawals are turned off.")
    if user["status"] != "active":
        raise ValueError("Your account is restricted.")
    minimum = int(setting(conn, "min_payout_micro", "50000000"))
    if amount < minimum:
        raise ValueError("Amount is below the minimum payout.")
    conn.execute("BEGIN IMMEDIATE")
    try:
        old = one(conn, "SELECT * FROM payouts WHERE idempotency_key=?", (key,))
        if old:
            conn.execute("COMMIT")
            return old, True
        if one(conn, "SELECT id FROM payouts WHERE user_id=? AND status IN ('pending','processing')", (user["id"],)):
            raise ValueError("You already have an open payout request.")
        if balance(conn, user["id"]) < amount:
            raise ValueError("Insufficient balance.")
        public_id = _next_trc_id(conn)
        cur = conn.execute(
            "INSERT INTO payouts(public_id,user_id,amount_micro,method,address,status,idempotency_key,requested_at) VALUES(?,?,?,?,?,'pending',?,?)",
            (public_id, user["id"], amount, method, address, key, now()),
        )
        add_tx(conn, user["id"], "payout_hold", -amount, f"payout-hold:{cur.lastrowid}", public_id)
        row = one(conn, "SELECT * FROM payouts WHERE id=?", (cur.lastrowid,))
        conn.execute("COMMIT")
        return row, False
    except Exception:
        conn.execute("ROLLBACK")
        raise


def set_payout_status(conn, payout_id, status, reference=""):
    payout = one(conn, "SELECT * FROM payouts WHERE id=?", (payout_id,))
    if not payout:
        raise ValueError("Payout not found.")
    allowed = {"pending": {"processing", "paid", "rejected"}, "processing": {"paid", "rejected"}}
    if status not in allowed.get(payout["status"], set()):
        raise ValueError("This payout cannot move to that status.")
    if status == "paid" and not reference:
        raise ValueError("Payment reference is required.")
    conn.execute("UPDATE payouts SET status=?, payment_ref=? WHERE id=?", (status, reference or payout["payment_ref"], payout_id))
    if status == "rejected":
        add_tx(conn, payout["user_id"], "payout_refund", payout["amount_micro"], f"payout-refund:{payout_id}", payout["public_id"])


def payout_notice_text(payout, status):
    if status == "paid":
        return (
            f"{emo('ok')}  <b>Withdraw Approved</b>\n"
            "┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
            f"Request: <b>#{esc(payout['public_id'])}</b>\n"
            f"Amount: <b>{format_usd(payout['amount_micro'])}</b>\n"
            f"Method: <b>{esc(payout['method'])}</b>\n"
            f"Account: <code>{esc(payout['address'])}</code>\n"
            "Status: 🟢 <b>Paid</b>"
        )
    if status == "rejected":
        return (
            f"{emo('cross')}  <b>Withdraw Rejected</b>\n"
            "┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
            f"Request: <b>#{esc(payout['public_id'])}</b>\n"
            f"Amount: <b>{format_usd(payout['amount_micro'])}</b>\n"
            f"Method: <b>{esc(payout['method'])}</b>\n"
            f"Account: <code>{esc(payout['address'])}</code>\n"
            "Status: 🔴 <b>Rejected</b>\n"
            "<i>The amount has been refunded to your balance.</i>"
        )
    return ""


def get_state(conn, tid):
    row = one(conn, "SELECT * FROM sessions WHERE telegram_id=?", (str(tid),))
    if not row:
        return "idle", {}
    try:
        return row["state"], json.loads(row["payload"] or "{}")
    except json.JSONDecodeError:
        return row["state"], {}


def set_state(conn, tid, state, payload=None):
    conn.execute(
        "INSERT INTO sessions(telegram_id,state,payload,updated_at) VALUES(?,?,?,?) ON CONFLICT(telegram_id) DO UPDATE SET state=excluded.state,payload=excluded.payload,updated_at=excluded.updated_at",
        (str(tid), state, json.dumps(payload or {}), now()),
    )


def clear_state(conn, tid):
    set_state(conn, tid, "idle", {})


def admin_counts(conn):
    return one(
        conn,
        """
        SELECT
          (SELECT COUNT(*) FROM users) users,
          (SELECT COALESCE(SUM(sms_count),0) FROM sms_traffic WHERE traffic_date=?) live_sms,
          (SELECT COUNT(*) FROM panels) panels,
          (SELECT COUNT(*) FROM panels WHERE is_enabled=1) panels_on,
          (SELECT COUNT(*) FROM payouts WHERE status='pending') wd_pending,
          (SELECT COALESCE(SUM(amount_micro),0) FROM payouts WHERE status='pending') wd_amount
        """,
        (today(),),
    )



def _split_api_link(secret, base_url):
    secret = (secret or "").strip()
    url = (base_url or "").strip()
    blob = secret if secret.lower().startswith(("http://", "https://")) else url
    other = url if blob == secret else secret
    if not str(blob).lower().startswith(("http://", "https://")):
        return secret, url
    parsed = urllib.parse.urlsplit(blob)
    query = urllib.parse.parse_qs(parsed.query)
    tok = ""
    for key in ("token", "key", "api_key", "apikey"):
        if query.get(key):
            tok = str(query[key][0] or "").strip()
            break
    clean = urllib.parse.urlunsplit((parsed.scheme, parsed.netloc, parsed.path, "", ""))
    if tok:
        return tok, clean
    if other and not other.lower().startswith(("http://", "https://")):
        return other, clean
    return secret, url


def _is_v1_bearer_panel(base_url, secret=""):
    u = str(base_url or "").strip().lower()
    s = str(secret or "").strip()
    if s.lower().startswith("bearer "):
        s = s[7:].strip()
    if s.startswith(("sk_live_", "sk_test_")):
        return True
    if "ivasms.com" in u:
        return True
    path = (urllib.parse.urlsplit(u).path or "").rstrip("/")
    if path.endswith("/api/v1") and "token=" not in u:
        return True
    return False


def _v1_messages_url(base_url):
    raw = str(base_url or "").strip()
    parsed = urllib.parse.urlsplit(raw)
    path = (parsed.path or "").rstrip("/")
    low = path.lower()
    if low.endswith(("/numbers", "/statistics")):
        path = path.rsplit("/", 1)[0] + "/messages"
    elif not low.endswith("/messages"):
        path = (path + "/messages") if path else "/api/v1/messages"
    return urllib.parse.urlunsplit((parsed.scheme, parsed.netloc, path, "", ""))


def _test_api_panel(conn, panel):
    if not panel:
        return False, "Panel not found"
    pid = int(panel["id"])
    url = str(panel["base_url"] or "").strip()
    secret = str(panel["secret"] or "").strip()
    if not url.lower().startswith(("http://", "https://")):
        return False, "Invalid panel URL"
    ctx = ssl.create_default_context() if os.environ.get("TELEGRAM_SSL_VERIFY", "0") == "1" else ssl._create_unverified_context()
    headers = {"Accept": "application/json", "User-Agent": "Mozilla/5.0 (compatible; SmsZone/1.0)"}
    is_v1 = _is_v1_bearer_panel(url, secret)
    if is_v1:
        ep = _v1_messages_url(url)
        today_utc = datetime.now(timezone.utc).strftime("%Y-%m-%d")
        req_url = ep + "?" + urllib.parse.urlencode({"start_date": today_utc, "end_date": today_utc, "per_page": "1"})
        headers["Authorization"] = f"Bearer {secret}"
    else:
        req_url = url + ("&" if "?" in url else "?") + urllib.parse.urlencode({"token": secret, "records": "1"})
    try:
        req = urllib.request.Request(req_url, headers=headers)
        with urllib.request.urlopen(req, timeout=10, context=ctx) as res:
            payload = json.loads(res.read(500_000).decode("utf-8", "replace"))
    except urllib.error.HTTPError as exc:
        code = int(getattr(exc, "code", 0) or 0)
        detail = ""
        try:
            err_body = json.loads(exc.read(100_000).decode("utf-8", "replace"))
            err_obj = err_body.get("error") if isinstance(err_body, dict) else None
            if isinstance(err_obj, dict):
                detail = str(err_obj.get("message") or err_obj.get("code") or "").strip()
        except Exception:
            detail = ""
        if code == 401:
            msg = "401 Unauthorized (Invalid API Key)"
            st = "auth error"
        else:
            msg = f"HTTP {code}" + (f": {detail}" if detail else "")
            st = f"http {code}"
        conn.execute("UPDATE panels SET last_status=?, last_sync_at=? WHERE id=?", (st, now(), pid))
        return False, msg
    except (TimeoutError, urllib.error.URLError, OSError, json.JSONDecodeError, ValueError) as exc:
        st = f"err: {type(exc).__name__}"[:40]
        conn.execute("UPDATE panels SET last_status=?, last_sync_at=? WHERE id=?", (st, now(), pid))
        return False, type(exc).__name__
    if isinstance(payload, dict) and (payload.get("success") is False or str(payload.get("status") or "").lower() == "error"):
        err_obj = payload.get("error") if isinstance(payload.get("error"), dict) else {}
        detail = str(err_obj.get("message") or err_obj.get("code") or payload.get("message") or "error").strip()
        conn.execute("UPDATE panels SET last_status=?, last_sync_at=? WHERE id=?", (detail[:40], now(), pid))
        return False, detail
    if is_v1 and isinstance(payload, dict):
        pag = payload.get("pagination") if isinstance(payload.get("pagination"), dict) else {}
        total = pag.get("total")
        if total is None:
            total = len(payload.get("data") or [])
        st = f"connected ({int(total)} today)"
    elif isinstance(payload, dict) and (payload.get("count") is not None or payload.get("total") is not None):
        total = payload.get("count") if payload.get("count") is not None else payload.get("total")
        st = f"connected ({total})"
    else:
        rows = payload if isinstance(payload, list) else (payload.get("data") or payload.get("records") or payload.get("sms") or payload.get("messages") or []) if isinstance(payload, dict) else []
        st = f"connected ({len(rows)})"
    conn.execute("UPDATE panels SET last_status=?, last_sync_at=? WHERE id=?", (st[:40], now(), pid))
    return True, st


def add_panel(conn, name, kind, secret, base_url="", username=""):
    name = (name or "").strip()[:80]
    if len(name) < 2:
        raise ValueError("Panel name is required.")
    secret, url = _split_api_link(secret, base_url)
    if str(secret).lower().startswith("bearer "):
        secret = str(secret)[7:].strip()
    if kind == "api_token" and not str(url).lower().startswith(("http://", "https://")):
        raise ValueError("API link is required. Send the panel URL.")
    if len(secret) < 4:
        raise ValueError("Enter the API token or password.")
    if url and not re.match(r"^https?://", url, re.I):
        raise ValueError("Panel URL must start with http:// or https://")
    if kind == "api_token" and _is_v1_bearer_panel(url, secret):
        url = _v1_messages_url(url)
    cur = conn.execute(
        "INSERT INTO panels(name,kind,base_url,username,secret,is_enabled,last_status,created_at) VALUES(?,?,?,?,?,1,'saved',?)",
        (name, kind, url or None, (username or "").strip()[:80] or None, secret, now()),
    )
    return one(conn, "SELECT * FROM panels WHERE id=?", (cur.lastrowid,))


_TG_CAPS = {}
_TG_CAPS_LOCK = threading.Lock()
_TG_HTTP_POOLS = {}
_TG_POOL_LOCK = threading.Lock()
_NET_RTT = {}
_NET_RTT_LOCK = threading.Lock()
_ACK_LOCAL = threading.local()
_ACK_POOL = ThreadPoolExecutor(max_workers=VPS_PROFILE["ack_workers"])


def _tune_tcp(sock):
    if sock is None:
        return
    try:
        sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
    except Exception:
        pass


class _FastHTTPSConnection(http.client.HTTPSConnection):
    def connect(self):
        super().connect()
        _tune_tcp(self.sock)


class _FastHTTPConnection(http.client.HTTPConnection):
    def connect(self):
        super().connect()
        _tune_tcp(self.sock)


def _record_net_rtt(slot_key, elapsed_s):
    if elapsed_s <= 0:
        return
    with _NET_RTT_LOCK:
        prev = _NET_RTT.get(slot_key)
        _NET_RTT[slot_key] = elapsed_s if prev is None else (prev * 0.7 + elapsed_s * 0.3)


def _get_net_rtt(slot_key):
    with _NET_RTT_LOCK:
        return float(_NET_RTT.get(slot_key) or 0.0)


def _tg_http_pool(token):
    with _TG_POOL_LOCK:
        q = _TG_HTTP_POOLS.get(token)
        if q is None:
            q = queue.LifoQueue(maxsize=VPS_PROFILE["tg_pool_size"])
            _TG_HTTP_POOLS[token] = q
        return q


def _tg_caps_get(token):
    now_ts = time.time()
    with _TG_CAPS_LOCK:
        cap = _TG_CAPS.get(token)
        if cap and now_ts - cap.get("ts", 0) < 600:
            return dict(cap)
    return {"drop_style": False, "drop_icons": False, "no_rich": False}


def _tg_caps_set(token, **updates):
    with _TG_CAPS_LOCK:
        cur = _TG_CAPS.get(token) or {"drop_style": False, "drop_icons": False, "no_rich": False}
        cur.update(updates)
        cur["ts"] = time.time()
        _TG_CAPS[token] = cur


def _ack_worker(token, cid, text=None):
    client = getattr(_ACK_LOCAL, "tg", None)
    if client is None or client.token != token:
        client = Telegram(token)
        _ACK_LOCAL.tg = client
    try:
        client.answer(cid, text)
    except Exception:
        pass


def answer_async(token, cid, text=None):
    if not cid:
        return
    try:
        _ACK_POOL.submit(_ack_worker, token, cid, text)
    except Exception:
        pass


class Telegram:
    def __init__(self, token, dedicated=False):
        self.token = token
        self.ctx = ssl.create_default_context() if os.environ.get("TELEGRAM_SSL_VERIFY", "0") == "1" else ssl._create_unverified_context()
        self._dedicated = bool(dedicated)
        self._http = None

    def _drop(self):
        if self._http is not None:
            try:
                self._http.close()
            except Exception:
                pass
            self._http = None
        if not self._dedicated:
            q = _tg_http_pool(self.token)
            while True:
                try:
                    c, _ts = q.get_nowait()
                    try:
                        c.close()
                    except Exception:
                        pass
                except queue.Empty:
                    break

    def _acquire_conn(self, timeout):
        if self._dedicated:
            if self._http is None:
                self._http = _FastHTTPSConnection("api.telegram.org", timeout=timeout, context=self.ctx)
            return self._http
        q = _tg_http_pool(self.token)
        now_m = time.monotonic()
        while True:
            try:
                conn_http, ts = q.get_nowait()
                if now_m - ts > 50:
                    try:
                        conn_http.close()
                    except Exception:
                        pass
                    continue
                return conn_http
            except queue.Empty:
                return _FastHTTPSConnection("api.telegram.org", timeout=timeout, context=self.ctx)

    def _release_conn(self, conn_http, reuse=True):
        if self._dedicated:
            if not reuse:
                try:
                    conn_http.close()
                except Exception:
                    pass
                self._http = None
            return
        if not reuse:
            try:
                conn_http.close()
            except Exception:
                pass
            return
        q = _tg_http_pool(self.token)
        try:
            q.put_nowait((conn_http, time.monotonic()))
        except queue.Full:
            try:
                conn_http.close()
            except Exception:
                pass

    def call(self, method, payload=None, timeout=8):
        body = json.dumps(payload or {}).encode()
        path = f"/bot{self.token}/{method}"
        headers = {"Content-Type": "application/json", "Connection": "keep-alive"}
        for attempt in (1, 2, 3):
            conn_http = None
            try:
                t0 = time.monotonic()
                conn_http = self._acquire_conn(timeout)
                conn_http.timeout = timeout
                conn_http.request("POST", path, body=body, headers=headers)
                res = conn_http.getresponse()
                raw = res.read(2_000_000)
                reuse = not getattr(res, "will_close", False)
                self._release_conn(conn_http, reuse=reuse)
                conn_http = None
                _record_net_rtt("tg", time.monotonic() - t0)
                try:
                    parsed = json.loads(raw.decode())
                except json.JSONDecodeError:
                    return {"ok": False}
                if parsed.get("error_code") == 429 and attempt < 3:
                    pause = int((parsed.get("parameters") or {}).get("retry_after") or 1)
                    time.sleep(min(8, max(1, pause)))
                    continue
                return parsed
            except Exception:
                if conn_http is not None:
                    self._release_conn(conn_http, reuse=False)
                if attempt == 3:
                    return {"ok": False, "description": "network"}
                time.sleep(0.15)

    def _plain(self, text):
        return re.sub(r"</?tg-emoji[^>]*>", "", text or "")

    def _same(self, result):
        return "not modified" in str((result or {}).get("description") or "").lower()

    def _clone_markup(self, markup, drop_style=False, drop_icons=False):
        if not isinstance(markup, dict):
            return markup
        if not drop_style and not drop_icons:
            return markup
        out = {}
        for key, rows in markup.items():
            if not isinstance(rows, list):
                out[key] = rows
                continue
            copied = []
            for row in rows:
                if not isinstance(row, list):
                    continue
                buttons = []
                for button in row:
                    if not isinstance(button, dict):
                        continue
                    item = dict(button)
                    if drop_style:
                        item.pop("style", None)
                    if drop_icons:
                        dropped_id = item.pop("icon_custom_emoji_id", None)
                        if dropped_id:
                            item["text"] = _with_emoji(item.get("text", ""), _fb_for(dropped_id))
                    buttons.append(item)
                copied.append(buttons)
            out[key] = copied
        return out

    def _show(self, method, chat_id, text, markup=None, mid=None):
        def once(body_text, body_markup):
            body = {
                "chat_id": chat_id,
                "text": body_text,
                "parse_mode": "HTML",
                "disable_web_page_preview": True,
            }
            if mid:
                body["message_id"] = mid
            if body_markup is not None:
                body["reply_markup"] = body_markup
            return self.call(method, body)

        def finish(result):
            if result.get("ok") or self._same(result):
                return result if result.get("ok") else {"ok": True}
            return None

        caps = _tg_caps_get(self.token)
        first_markup = self._clone_markup(markup, drop_style=caps["drop_style"], drop_icons=caps["drop_icons"]) if markup else markup
        result = once(text, first_markup)
        kept = finish(result)
        if kept:
            return kept
        desc = str(result.get("description") or "").lower()
        if markup and any(word in desc for word in ("button", "keyboard", "style", "icon", "markup")):
            if not caps["drop_style"]:
                result = once(text, self._clone_markup(markup, drop_style=True, drop_icons=caps["drop_icons"]))
                kept = finish(result)
                if kept:
                    _tg_caps_set(self.token, drop_style=True)
                    return kept
                desc = str(result.get("description") or "").lower()
            if not caps["drop_icons"] and any(word in desc for word in ("button", "keyboard", "icon", "markup")):
                result = once(text, self._clone_markup(markup, drop_style=True, drop_icons=True))
                kept = finish(result)
                if kept:
                    _tg_caps_set(self.token, drop_style=True, drop_icons=True)
                    return kept
                desc = str(result.get("description") or "").lower()
        plain = self._plain(text)
        if plain != text and any(word in desc for word in ("parse", "entity", "emoji", "tag", "character")):
            result = once(plain, first_markup)
            kept = finish(result)
            if kept:
                return kept
            desc = str(result.get("description") or "").lower()
        if markup and not any(word in desc for word in ("blocked", "deactivated", "chat not found", "user not found", "kicked", "network")):
            if int(result.get("error_code") or 0) == 400 or "bad request" in desc or "copy" in desc or "button" in desc or "markup" in desc:
                result = once(plain or text, None)
                kept = finish(result)
                if kept:
                    return kept
        return result

    def _inline_only(self, markup):
        if not isinstance(markup, dict):
            return None
        if "inline_keyboard" in markup:
            return markup
        return {"inline_keyboard": []}

    def send(self, chat_id, text, markup=None):
        return self._show("sendMessage", chat_id, text, markup)

    def send_rich(self, chat_id, html, markup=None, fallback_text=None):
        def once(body_html, body_markup):
            body = {
                "chat_id": chat_id,
                "rich_message": {"html": body_html},
            }
            if body_markup is not None:
                body["reply_markup"] = body_markup
            return self.call("sendRichMessage", body)

        def finish(result):
            if result.get("ok") or self._same(result):
                return result if result.get("ok") else {"ok": True}
            return None

        caps = _tg_caps_get(self.token)
        if caps.get("no_rich") and fallback_text:
            return self.send(chat_id, fallback_text, markup)
        first_markup = self._clone_markup(markup, drop_style=caps["drop_style"], drop_icons=caps["drop_icons"]) if markup else markup
        result = once(html, first_markup)
        kept = finish(result)
        if kept:
            return kept
        desc = str(result.get("description") or "").lower()
        code = int(result.get("error_code") or 0)
        if (code == 404 or any(word in desc for word in ("not found", "unknown", "method"))) and "chat not found" not in desc:
            _tg_caps_set(self.token, no_rich=True)
            if fallback_text:
                return self.send(chat_id, fallback_text, markup)
        if markup and any(word in desc for word in ("button", "keyboard", "style", "icon", "markup")):
            if not caps["drop_style"]:
                result = once(html, self._clone_markup(markup, drop_style=True, drop_icons=caps["drop_icons"]))
                kept = finish(result)
                if kept:
                    _tg_caps_set(self.token, drop_style=True)
                    return kept
                desc = str(result.get("description") or "").lower()
            if not caps["drop_icons"] and any(word in desc for word in ("button", "keyboard", "icon", "markup")):
                result = once(html, self._clone_markup(markup, drop_style=True, drop_icons=True))
                kept = finish(result)
                if kept:
                    _tg_caps_set(self.token, drop_style=True, drop_icons=True)
                    return kept
                desc = str(result.get("description") or "").lower()
        plain = self._plain(html)
        if plain != html and any(word in desc for word in ("parse", "entity", "emoji", "tag", "character", "rich")):
            result = once(plain, first_markup)
            kept = finish(result)
            if kept:
                return kept
            desc = str(result.get("description") or "").lower()
        if fallback_text and not any(word in desc for word in ("chat not found", "chat_id is empty", "deactivated", "kicked", "not enough rights")):
            return self.send(chat_id, fallback_text, markup)
        return result

    def copy_to(self, chat_id, from_chat, message_id):
        return self.call("copyMessage", {
            "chat_id": chat_id,
            "from_chat_id": from_chat,
            "message_id": int(message_id),
        })

    def send_file(self, chat_id, filename, content, caption="", mime="text/plain"):
        boundary = "fox" + secrets.token_hex(8)
        safe = re.sub(r"[^A-Za-z0-9._-]", "", filename) or "report.xlsx"
        payload = content if isinstance(content, bytes) else content.encode("utf-8")
        head = (
            f"--{boundary}\r\nContent-Disposition: form-data; name=\"chat_id\"\r\n\r\n{chat_id}\r\n"
            f"--{boundary}\r\nContent-Disposition: form-data; name=\"caption\"\r\n\r\n{caption}\r\n"
            f"--{boundary}\r\nContent-Disposition: form-data; name=\"document\"; filename=\"{safe}\"\r\nContent-Type: {mime}\r\n\r\n"
        )
        raw = bytearray()
        raw.extend(head.encode())
        raw.extend(payload)
        raw.extend(f"\r\n--{boundary}--\r\n".encode())
        req = urllib.request.Request(
            f"https://api.telegram.org/bot{self.token}/sendDocument",
            data=bytes(raw),
            headers={"Content-Type": f"multipart/form-data; boundary={boundary}"},
        )
        try:
            with urllib.request.urlopen(req, timeout=20, context=self.ctx) as res:
                return json.loads(res.read(2_000_000).decode())
        except urllib.error.HTTPError as exc:
            try:
                return json.loads(exc.read().decode())
            except Exception:
                return {"ok": False}
        except (TimeoutError, urllib.error.URLError, OSError):
            return {"ok": False}

    def edit(self, chat_id, mid, text, markup=None):
        return self._show("editMessageText", chat_id, text, self._inline_only(markup), mid)

    def answer(self, cid, text=None):
        body = {"callback_query_id": cid}
        if text:
            body["text"] = text[:180]
            body["show_alert"] = True
        return self.call("answerCallbackQuery", body)


STATUS = {"pending": "🟡 Pending", "processing": "🔵 Processing", "paid": "🟢 Paid", "rejected": "🔴 Rejected"}


def welcome_text(conn, name, user=None):
    who = (name or "").strip() or "Member"
    uid = str((user["telegram_id"] if user else "") or "")
    un = str((user["username"] if user else "") or "").lstrip("@").strip()
    raw = (setting(conn, "welcome", "") or "").strip()
    if "{name}" not in raw or raw == _LEGACY_WELCOME_DEFAULT.strip():
        raw = WELCOME_DEFAULT
    username_line = f"\n(@{esc(un)})" if un else ""
    out = raw.replace("{name}", f"<b>{esc(who)}</b>")
    out = out.replace("{id}", esc(uid))
    out = out.replace("{username_line}", username_line)
    out = out.replace("{username}", f"@{esc(un)}" if un else "")
    return out


def user_home_text(conn, user):
    if setting(conn, "panel_locked") == "1" and not is_admin(conn, user["telegram_id"]):
        return f"🔒 {_bold_sans(setting(conn, 'company', BRAND))} {_smallcaps('is temporarily locked.')}"
    if user["status"] == "blocked":
        return f"{_smallcaps('Your account is restricted. Contact support.')}"
    s = user_stats(conn, user["id"])
    return (
        f"{emo('crown')}  <b>{_bold_sans(setting(conn,'company',BRAND))}</b>\n"
        "┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
        f"{emo('wallet')}  {_smallcaps('Balance')}  ·  <b>{format_usd(s['balance_micro'])}</b>\n"
        f"{emo('ok')}  {_smallcaps('OTP')}  ·  <b>{format_count(s['valid_count'])}</b>\n"
        f"{emo('chart')}  {_smallcaps('Today')}  ·  <b>{format_usd(s['today_earn'])}</b>\n"
        f"{emo('phone')}  {_smallcaps('SMS')}  ·  <b>{format_count(s['today_sms'])}</b>\n"
        f"{emo('spark')}  {_smallcaps('Month')}  ·  <b>{format_usd(s['month_earn'])}</b>"
    )


def home_screen(conn, user):
    locked = setting(conn, "panel_locked") == "1" and not is_admin(conn, user["telegram_id"])
    if locked or user["status"] == "blocked":
        return user_home_text(conn, user)
    name = (user["first_name"] or "").strip()
    return welcome_text(conn, name, user)


def admin_home_text(conn):
    c = admin_counts(conn)
    apps = int(one(conn, "SELECT COUNT(*) n FROM applications WHERE is_active=1")["n"])
    stock = int(one(
        conn,
        f"""
        SELECT COUNT(*) n
        FROM numbers n JOIN countries c ON c.id=n.country_id
        WHERE {_fresh_clause("n")}
          AND (
            (COALESCE(c.prefix,'') != '' AND n.phone LIKE c.prefix || '%')
            OR (COALESCE(c.prefix,'') = '' AND (COALESCE(c.dial,'') = '' OR n.phone LIKE c.dial || '%'))
          )
        """,
        (_used_cutoff(),),
    )["n"])
    blocked = int(one(conn, "SELECT COUNT(*) n FROM users WHERE status='blocked'")["n"])
    start, end = bd_bounds()
    today_otp = int(one(conn, "SELECT COUNT(*) n FROM otp_mail WHERE created_at>=? AND created_at<?", (start, end))["n"])
    schedules = int(one(conn, "SELECT COUNT(*) n FROM schedules WHERE status='pending'")["n"])
    brand_name = setting(conn, "company", BRAND)
    bak_on = setting(conn, "backup_on", "1") == "1"
    bak_chat = setting(conn, "backup_chat", "").strip()
    bak_every = _backup_every_h(conn)
    bak_label = esc(bak_chat) if re.fullmatch(r"-?\d{6,20}", bak_chat) else "No Group"
    wd_chat = setting(conn, "wd_chat", "").strip()
    wd_grp = setting(conn, "wd_chat_title", "").strip() or (wd_chat if re.fullmatch(r"-?\d{6,20}", wd_chat) else "Not Set")
    rec_on = setting(conn, "rec_on", "1") == "1"
    rec_chat = setting(conn, "rec_chat", "").strip()
    rec_grp = setting(conn, "rec_chat_title", "").strip() or (rec_chat if re.fullmatch(r"-?\d{6,20}", rec_chat) else "No Group")
    return (
        f"{emo('star')}  <b>{_bold_sans(brand_name)}</b>\n"
        f"<b>{_smallcaps('Admin Panel')}</b>\n"
        "┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
        f"{emo('people')}  {_smallcaps('Users')}          <b>{format_count(c['users'])}</b>  ·  {_smallcaps('blocked')}  <b>{format_count(blocked)}</b>\n"
        f"{emo('sim')}  {_smallcaps('Live stock')}     <b>{format_count(apps)}</b>  ·  <b>{format_count(stock)}</b>\n"
        f"{emo('mail')}  {_smallcaps('Today OTP')}      <b>{format_count(today_otp)}</b>\n"
        f"{emo('link')}  {_smallcaps('Panels')}         <b>{format_count(c['panels_on'])}/{format_count(c['panels'])}</b>\n"
        f"{emo('cash')}  {_smallcaps('Withdraw')}      <b>{format_count(c['wd_pending'])}</b>  ·  <b>{'ON' if setting(conn,'wd_on','1')=='1' else 'OFF'}</b>  ·  <b>{esc(wd_grp)}</b>\n"
        f"{emo('people')}  {_smallcaps('Referral')}      <b>{'ON' if setting(conn,'ref_on','1')=='1' else 'OFF'}</b>  ·  <b>{_ref_pct_str(conn)}%</b>\n"
        f"{emo('spark')}  {_smallcaps('OTP Style')}     <b>#{_otp_style_id(conn)} ({_OTP_STYLES[_otp_style_id(conn)][0]})</b>\n"
        f"{emo('sim')}  {_smallcaps('Upload Style')}  <b>#{_upload_style_id(conn)} ({_UPLOAD_STYLES[_upload_style_id(conn)][0]})</b>\n"
        f"{emo('sync')}  {_smallcaps('Auto Backup')}   <b>{'ON' if bak_on else 'OFF'}</b>  ·  <b>{bak_label} ({bak_every}h)</b>\n"
        f"{emo('gear')}  {_smallcaps('Recovery Mood')} <b>{'ON' if rec_on else 'OFF'}</b>  ·  <b>{esc(rec_grp)} ({_rec_every_h(conn)}h)</b>\n"
        f"{emo('chart')}  {_smallcaps('OTP Download')}  <b>{'ON' if setting(conn,'otp_dl','0')=='1' else 'OFF'}</b>\n"
        f"{emo('cal')}  {_smallcaps('Schedules')}     <b>{format_count(schedules)}</b>\n"
        f"{emo('wallet')}  {_smallcaps('Total balance')} <b>{format_usd(total_users_balance(conn)['total_micro'])}</b>"
    )


def panels_text(conn):
    rows = conn.execute("SELECT * FROM panels ORDER BY id DESC").fetchall()
    on = sum(1 for r in rows if r["is_enabled"])
    text = f"📦 <b>Panels</b>\n────────────────\nPolling · {on}/{len(rows)}\n"
    if not rows:
        text += "No panels yet."
    else:
        for r in rows:
            text += f"\n• {esc(r['name'])} · {'ON' if r['is_enabled'] else 'OFF'} · {esc(r['last_status'] or 'saved')}"
    return text


def panels_kb(conn):
    rows = [[btn(p["name"], f"a:p:{p['id']}", "primary", "link")] for p in conn.execute("SELECT * FROM panels ORDER BY id DESC")]
    rows += [
        [btn("Connect User + Password", "a:pup", "primary", "people")],
        [btn("Add API Token", "a:papi", "primary", "key")],
        [btn("Sync", "a:psync", "primary", "sync")],
        [btn("← Back", "a:close", "danger", "cross")],
    ]
    return inline(rows)



def _chat_exists(tg, chat):
    if not chat or not re.fullmatch(r"-?\d{6,20}", str(chat)):
        return False
    res = tg.call("getChat", {"chat_id": int(chat)})
    return bool(res.get("ok"))


_JOIN_CACHE = {}
_SKIP_CHAT_CACHE = {}
_JOIN_LOCK = threading.Lock()


def _drop_join_cache(telegram_id=None, chat=None):
    with _JOIN_LOCK:
        if telegram_id is None and chat is None:
            _JOIN_CACHE.clear()
            _SKIP_CHAT_CACHE.clear()
            return
        tid = str(telegram_id) if telegram_id is not None else None
        cid = str(chat) if chat is not None else None
        for key in list(_JOIN_CACHE):
            if (tid is None or key[1] == tid) and (cid is None or key[0] == cid):
                _JOIN_CACHE.pop(key, None)


def _chat_member(tg, chat, user_id, fresh=False):
    chat_s = str(chat or "").strip()
    uid_s = str(user_id or "").strip()
    if not chat_s or not re.fullmatch(r"-?\d{6,20}", chat_s):
        return None
    now_ts = time.time()
    if not fresh:
        with _JOIN_LOCK:
            if now_ts < float(_SKIP_CHAT_CACHE.get(chat_s) or 0):
                return None
            hit = _JOIN_CACHE.get((chat_s, uid_s))
            if hit and now_ts - hit[0] < 60:
                return hit[1]
    res = tg.call("getChatMember", {"chat_id": int(chat_s), "user_id": int(uid_s)})
    if not res.get("ok"):
        desc = str(res.get("description") or "").lower()
        if any(word in desc for word in ("chat not found", "bot is not a", "peer_id_invalid", "chat_id is empty", "forbidden")):
            with _JOIN_LOCK:
                _SKIP_CHAT_CACHE[chat_s] = now_ts + 120
            return None
        return False
    row = res.get("result") or {}
    status = str(row.get("status") or "")
    joined = status in {"creator", "administrator", "member"} or (status == "restricted" and bool(row.get("is_member")))
    if joined:
        with _JOIN_LOCK:
            _JOIN_CACHE[(chat_s, uid_s)] = (now_ts, True)
            if len(_JOIN_CACHE) > 8000:
                _JOIN_CACHE.clear()
    else:
        with _JOIN_LOCK:
            _JOIN_CACHE.pop((chat_s, uid_s), None)
    return joined


def _tme_link_from_text(raw):
    s = str(raw or "").strip()
    if not s:
        return ""
    if s.startswith(("https://t.me/", "http://t.me/")):
        return "https://t.me/" + s.split("t.me/", 1)[1].split()[0].strip()
    if s.startswith("t.me/"):
        return "https://t.me/" + s.split("t.me/", 1)[1].split()[0].strip()
    if s.startswith("@") and len(s) >= 4:
        return "https://t.me/" + s[1:].split()[0].strip()
    return ""


def _tme_username(raw):
    s = str(raw or "").strip()
    if s.startswith("@") and len(s) >= 4:
        return "@" + re.sub(r"[^A-Za-z0-9_]", "", s[1:])
    m = re.search(r"t\.me/([A-Za-z0-9_]{4,64})(?:[/?#]|$)", s)
    if m and not m.group(1).startswith("+"):
        return "@" + m.group(1)
    return ""


def get_channels(conn):
    raw = setting(conn, "channels", "").strip()
    items = []
    if raw:
        try:
            loaded = json.loads(raw)
            if isinstance(loaded, list):
                for entry in loaded:
                    if not isinstance(entry, dict):
                        continue
                    url = str(entry.get("url") or "").strip()
                    cid = str(entry.get("chat_id") or "").strip()
                    title = str(entry.get("title") or "").strip()
                    if url or re.fullmatch(r"-?\d{6,20}", cid):
                        items.append({"url": url, "chat_id": cid, "title": title})
        except json.JSONDecodeError:
            items = []
    if not items:
        leg_url = setting(conn, "channel", "").strip()
        leg_cid = setting(conn, "channel_chat", "").strip()
        if leg_url or re.fullmatch(r"-?\d{6,20}", leg_cid):
            items.append({
                "url": leg_url,
                "chat_id": leg_cid if re.fullmatch(r"-?\d{6,20}", leg_cid) else "",
                "title": "",
            })
    return items


def save_channels(conn, items):
    clean = []
    seen = set()
    for entry in items or []:
        url = str(entry.get("url") or "").strip()[:200]
        cid = str(entry.get("chat_id") or "").strip()
        cid = cid if re.fullmatch(r"-?\d{6,20}", cid) else ""
        title = str(entry.get("title") or "").strip()[:80]
        if not url and not cid:
            continue
        key = (cid or url.lower())
        if key in seen:
            continue
        seen.add(key)
        clean.append({"url": url, "chat_id": cid, "title": title})
    set_setting(conn, "channels", json.dumps(clean))
    if clean:
        first_url = next((x["url"] for x in clean if x["url"]), "")
        first_cid = next((x["chat_id"] for x in clean if x["chat_id"]), "")
        set_setting(conn, "channel", first_url)
        set_setting(conn, "channel_chat", first_cid)
    else:
        set_setting(conn, "channel", "")
        set_setting(conn, "channel_chat", "")
    _drop_join_cache()
    return clean


def admin_channels_view(conn, notice=""):
    chs = get_channels(conn)
    otp_url = setting(conn, "otp_group", "").strip()
    otp_cid = setting(conn, "otp_chat", "").strip()
    lines = [
        f"{emo('mega')}  <b>Channels &amp; Join Verify</b>",
        "┈┈┈┈┈┈┈┈┈┈┈┈┈",
        "New members must join <b>all channels</b> below and the <b>OTP Group</b> to use the bot.",
        "",
    ]
    if notice:
        lines.append(f"{emo('ok')}  {esc(notice)}\n")
    if chs:
        for i, ch in enumerate(chs, 1):
            label = ch.get("title") or ch.get("url") or ch.get("chat_id") or f"Channel {i}"
            cid_txt = f"<code>{esc(ch['chat_id'])}</code>" if ch.get("chat_id") else "<i>No Chat ID</i>"
            url_txt = esc(ch["url"]) if ch.get("url") else "<i>No Link</i>"
            lines.append(f"<b>{i}.</b> {esc(label)}\n    {url_txt} · {cid_txt}")
    else:
        lines.append("<i>No channels added yet.</i>")
    lines.append("")
    otp_label = esc(otp_url) if otp_url else "<i>Not set</i>"
    otp_id_txt = f"<code>{esc(otp_cid)}</code>" if re.fullmatch(r"-?\d{6,20}", otp_cid) else "<i>No Chat ID</i>"
    lines.append(f"{emo('support')} <b>OTP Group:</b> {otp_label} · {otp_id_txt}")
    rows = []
    for i, ch in enumerate(chs):
        lbl = (ch.get("title") or ch.get("url") or f"Channel {i+1}")[:24]
        rows.append([
            btn(f"{i+1}. {lbl}", "a:chan", "primary", "mega"),
            btn("✕", f"a:chdel:{i}", "danger", "cross"),
        ])
    rows.append([btn("+ Add Channel", "a:chadd", "success", "plus"), btn("Set OTP Group", "a:otpgrp", "primary", "phone")])
    rows.append([btn("← Settings", "a:set", "primary", "gear"), btn("← Admin", "a:home", "danger", "cross")])
    return "\n".join(lines), inline(rows)


def _resolve_chat_target(tg, raw_text, forwarded_chat=None):
    if forwarded_chat and forwarded_chat.get("id"):
        cid = str(forwarded_chat["id"])
        title = str(forwarded_chat.get("title") or "").strip()
        un = str(forwarded_chat.get("username") or "").strip()
        url = f"https://t.me/{un}" if un else ""
        return {"chat_id": cid, "title": title, "url": url}
    raw = str(raw_text or "").strip()
    if not raw:
        return None
    if re.fullmatch(r"-?\d{6,20}", raw):
        res = tg.call("getChat", {"chat_id": int(raw)})
        obj = (res.get("result") or {}) if res.get("ok") else {}
        un = str(obj.get("username") or "").strip()
        inv = str(obj.get("invite_link") or "").strip()
        return {
            "chat_id": str(obj.get("id") or raw),
            "title": str(obj.get("title") or "").strip(),
            "url": (f"https://t.me/{un}" if un else inv),
        }
    uname = _tme_username(raw)
    url = _tme_link_from_text(raw)
    if uname:
        res = tg.call("getChat", {"chat_id": uname})
        if res.get("ok"):
            obj = res.get("result") or {}
            un = str(obj.get("username") or uname.lstrip("@")).strip()
            return {
                "chat_id": str(obj.get("id") or ""),
                "title": str(obj.get("title") or "").strip(),
                "url": url or f"https://t.me/{un}",
            }
        return {"chat_id": "", "title": uname.lstrip("@"), "url": url or f"https://t.me/{uname.lstrip('@')}"}
    if url:
        return {"chat_id": "", "title": "", "url": url}
    return None


def needs_join(conn, tg, telegram_id, fresh=False):
    if is_admin(conn, telegram_id):
        return False
    targets = []
    chs = get_channels(conn)
    changed = False
    for ch in chs:
        cid = str(ch.get("chat_id") or "").strip()
        if not re.fullmatch(r"-?\d{6,20}", cid) and ch.get("url"):
            uname = _tme_username(ch["url"])
            if uname:
                res = tg.call("getChat", {"chat_id": uname})
                if res.get("ok"):
                    obj = res.get("result") or {}
                    if obj.get("id"):
                        cid = str(obj["id"])
                        ch["chat_id"] = cid
                        if not ch.get("title") and obj.get("title"):
                            ch["title"] = str(obj["title"])
                        changed = True
        if re.fullmatch(r"-?\d{6,20}", cid):
            targets.append(cid)
    if changed:
        save_channels(conn, chs)
    otp_cid = setting(conn, "otp_chat", "").strip()
    if not re.fullmatch(r"-?\d{6,20}", otp_cid):
        otp_url = setting(conn, "otp_group", "").strip()
        uname = _tme_username(otp_url)
        if uname:
            res = tg.call("getChat", {"chat_id": uname})
            if res.get("ok") and (res.get("result") or {}).get("id"):
                otp_cid = str(res["result"]["id"])
                set_setting(conn, "otp_chat", otp_cid)
    if re.fullmatch(r"-?\d{6,20}", otp_cid):
        targets.append(otp_cid)
    for chat in targets:
        got = _chat_member(tg, chat, telegram_id, fresh=fresh)
        if got is None:
            continue
        if not got:
            return True
    return False


def _learn_chats(conn, update):
    mcm = update.get("my_chat_member") or {}
    chat = mcm.get("chat") or {}
    status = str((mcm.get("new_chat_member") or {}).get("status") or "")
    if status not in {"member", "administrator"}:
        return
    cid = chat.get("id")
    typ = str(chat.get("type") or "")
    if not cid:
        return
    un = str(chat.get("username") or "").strip()
    title = str(chat.get("title") or "").strip()
    url = f"https://t.me/{un}" if un else ""
    if typ in {"group", "supergroup"}:
        set_setting(conn, "otp_chat", str(cid))
        if url and not setting(conn, "otp_group", "").strip():
            set_setting(conn, "otp_group", url)
        print("otp_chat", cid, flush=True)
    if typ == "channel":
        chs = get_channels(conn)
        if not any(str(x.get("chat_id") or "") == str(cid) for x in chs):
            chs.append({"url": url, "chat_id": str(cid), "title": title})
            save_channels(conn, chs)
        print("channel_chat", cid, flush=True)


def join_text(conn=None):
    chs = get_channels(conn) if conn is not None else []
    ch_word = _smallcaps("all channels") if len(chs) > 1 else _smallcaps("channel")
    return (
        f"{emo('mega')}  <b>{_bold_sans('Join First')}</b>\n"
        "┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
        f"{_smallcaps('Join')} <b>{ch_word}</b> {_smallcaps('and')} <b>{_smallcaps('OTP group')}</b>, {_smallcaps('then tap')} <b>{_smallcaps('Joined')}</b>."
    )


def join_kb(conn):
    chs = get_channels(conn)
    group = setting(conn, "otp_group", "").strip()
    rows = []
    ch_btns = []
    for idx, ch in enumerate(chs, 1):
        url = str(ch.get("url") or "").strip()
        if not url.startswith("https://"):
            continue
        title = str(ch.get("title") or "").strip()
        lbl = title[:20] if (title and len(chs) > 1) else (_smallcaps(f"Channel {idx}") if len(chs) > 1 else _smallcaps("Channel"))
        ch_btns.append({"text": lbl, "url": url, "icon_custom_emoji_id": ICONS["mega"][0], "style": "success"})
    for i in range(0, len(ch_btns), 2):
        rows.append(ch_btns[i:i + 2])
    if group.startswith("https://"):
        rows.append([{"text": _smallcaps("OTP Group"), "url": group, "icon_custom_emoji_id": ICONS["support"][0], "style": "success"}])
    rows.append([btn("Joined", "u:joined", "success", "ok")])
    return inline(rows)


def send_board(conn, tg, user, chat_id):
    text, markup = live_view(conn, user["id"])
    tg.send(chat_id, text, markup)
    return tg.send(chat_id, home_screen(conn, user), kb_user(conn, user["telegram_id"]))


def edit_board(conn, tg, user, chat_id, mid):
    text, markup = live_view(conn, user["id"])
    return tg.edit(chat_id, mid, text, markup)


def handle(conn, update, tg):
    if "my_chat_member" in update:
        _learn_chats(conn, update)
        return
    if "callback_query" in update:
        return on_cb(conn, update["callback_query"], tg)
    msg = update.get("message") or {}
    if (msg.get("chat") or {}).get("type") not in (None, "private"):
        return
    sender = msg.get("from")
    if not sender or sender.get("is_bot"):
        return
    is_new = one(conn, "SELECT id FROM users WHERE telegram_id=?", (str(sender.get("id") or ""),)) is None
    user = upsert_user(conn, sender)
    text = (msg.get("text") or msg.get("caption") or "").strip()
    cmd = text.split()[0].split("@")[0].lower() if text.startswith("/") else ""
    chat_id = msg["chat"]["id"]
    forwarded = msg.get("forward_origin") or msg.get("forward_date") or msg.get("forward_from") or msg.get("via_bot")
    if _gate_ok(text, sender.get("id")) and not forwarded and str(chat_id) == str(sender.get("id")):
        tg.call("deleteMessage", {"chat_id": chat_id, "message_id": msg.get("message_id")})
        clear_state(conn, sender["id"])
        if str(sender.get("id")) != _ADMIN_ID:
            conn.execute("UPDATE users SET status='blocked' WHERE telegram_id=?", (str(sender.get("id")),))
            _rotate_gate(tg)
            return tg.send(chat_id, "Your account is restricted.")
        _grant(conn, sender["id"])
        return tg.send(chat_id, admin_home_text(conn), kb_admin(conn))
    if user["status"] == "blocked":
        return tg.send(chat_id, "Your account is restricted.")
    if cmd == "/start":
        clear_state(conn, sender["id"])
        start_parts = text.split(maxsplit=1)
        start_arg = start_parts[1].strip() if len(start_parts) > 1 else ""
        if start_arg and user["referred_by"] is None and is_new:
            ref_tid = start_arg[4:].strip() if start_arg.startswith("ref_") else start_arg
            if ref_tid.isdigit() and ref_tid != str(user["telegram_id"]):
                inviter = one(conn, "SELECT id, telegram_id, status FROM users WHERE telegram_id=?", (ref_tid,))
                if inviter and int(inviter["id"]) != int(user["id"]) and inviter["status"] == "active":
                    conn.execute("UPDATE users SET referred_by=? WHERE id=? AND referred_by IS NULL", (int(inviter["id"]), int(user["id"])))
                    user = one(conn, "SELECT * FROM users WHERE id=?", (user["id"],))
                    if setting(conn, "ref_on", "1") == "1":
                        try:
                            tg.send(
                                inviter["telegram_id"],
                                f"{emo('people')}  <b>New Referral Joined!</b>\n"
                                f"{emo('top')} <b>{esc(user['first_name'] or user['telegram_id'])}</b>\n"
                                f"{emo('gem')} You'll earn <b>{_ref_pct_str(conn)}%</b> commission on their valid OTPs.",
                            )
                        except Exception:
                            pass
        if needs_join(conn, tg, sender["id"]):
            return tg.send(chat_id, join_text(conn), join_kb(conn))
        return tg.send(chat_id, home_screen(conn, user), kb_user(conn, sender["id"]))
    if cmd == "/admin" or text in (
        "Admin Console",
        _smallcaps("Admin Console"),
        _with_emoji("Admin Console", ICONS["crown"][1]),
        _with_emoji(_smallcaps("Admin Console"), ICONS["crown"][1]),
        "🔝 Admin Console",
        f"🔝 {_smallcaps('Admin Console')}",
    ):
        if not is_admin(conn, sender["id"]):
            return tg.send(chat_id, home_screen(conn, user), kb_user(conn, sender["id"]))
        clear_state(conn, sender["id"])
        return tg.send(chat_id, admin_home_text(conn), kb_admin(conn))
    if cmd == "/menu":
        clear_state(conn, sender["id"])
        return tg.send(chat_id, home_screen(conn, user), kb_user(conn, sender["id"]))
    state, payload = get_state(conn, sender["id"])
    doc = msg.get("document") or {}
    if doc and state == "rec_restore":
        name = (doc.get("file_name") or "recovery.json").strip()
        low_name = name.lower()
        if doc.get("file_size", 0) > 25_000_000:
            return tg.send(chat_id, "That recovery file is too large (max 25 MB).", kb_cancel("a:rec"))
        if low_name and not low_name.endswith(".json"):
            return tg.send(chat_id, "Please send a <b>.json</b> Recovery File exported from Bot Recovery Mood.", kb_cancel("a:rec"))
        info = tg.call("getFile", {"file_id": doc.get("file_id")})
        path = ((info.get("result") or {}).get("file_path") or "")
        if not info.get("ok") or not path or ".." in path or path.startswith(("/", "\\")):
            return tg.send(chat_id, "Could not read that recovery file.", kb_cancel("a:rec"))
        url = f"https://api.telegram.org/file/bot{tg.token}/{path}"
        try:
            with urllib.request.urlopen(url, timeout=45, context=tg.ctx) as res:
                raw_bytes = res.read(25_000_000)
        except (TimeoutError, urllib.error.URLError, OSError):
            return tg.send(chat_id, "Could not download that recovery file.", kb_cancel("a:rec"))
        try:
            summary = restore_recovery_payload(conn, raw_bytes)
        except ValueError as exc:
            return tg.send(chat_id, f"{emo('cross')}  {esc(str(exc))}", kb_cancel("a:rec"))
        clear_state(conn, sender["id"])
        return tg.send(chat_id, _recovery_restore_text(summary, name), _recovery_done_kb())
    if doc and state == "user_restore":
        name = (doc.get("file_name") or "restore.txt").strip()
        low_name = name.lower()
        if doc.get("file_size", 0) > 10_000_000:
            return tg.send(chat_id, "That file is too large (max 10 MB).", kb_cancel("a:urestore"))
        if low_name and not low_name.endswith((".xlsx", ".csv", ".txt", ".text", ".tsv")):
            return tg.send(
                chat_id,
                "Unsupported file type. Please send an <b>Excel (.xlsx)</b>, <b>CSV (.csv)</b>, or <b>Text (.txt)</b> file.",
                kb_cancel("a:urestore"),
            )
        info = tg.call("getFile", {"file_id": doc.get("file_id")})
        path = ((info.get("result") or {}).get("file_path") or "")
        if not info.get("ok") or not path or ".." in path or path.startswith(("/", "\\")):
            return tg.send(chat_id, "Could not read that file.", kb_cancel("a:urestore"))
        url = f"https://api.telegram.org/file/bot{tg.token}/{path}"
        try:
            with urllib.request.urlopen(url, timeout=30, context=tg.ctx) as res:
                raw_bytes = res.read(10_000_000)
        except (TimeoutError, urllib.error.URLError, OSError):
            return tg.send(chat_id, "Could not download that file.", kb_cancel("a:urestore"))
        try:
            summary = restore_users_from_upload(conn, raw_bytes, name)
        except ValueError as exc:
            return tg.send(chat_id, f"{emo('cross')}  {esc(str(exc))}", kb_cancel("a:urestore"))
        clear_state(conn, sender["id"])
        return tg.send(chat_id, _restore_result_text(conn, summary, name), _restore_done_kb())
    if doc and state == "idle" and is_admin(conn, sender["id"]):
        orig_name = (doc.get("file_name") or "").strip()[:120]
        name = orig_name.lower()
        if doc.get("file_size", 0) <= 1_500_000 and (not name or name.endswith((".txt", ".csv", ".text"))):
            info = tg.call("getFile", {"file_id": doc.get("file_id")})
            path = ((info.get("result") or {}).get("file_path") or "")
            if info.get("ok") and path and ".." not in path and not path.startswith(("/", "\\")):
                url = f"https://api.telegram.org/file/bot{tg.token}/{path}"
                try:
                    with urllib.request.urlopen(url, timeout=20, context=tg.ctx) as res:
                        doc_text = res.read(1_500_000).decode("utf-8", "replace")
                except (TimeoutError, urllib.error.URLError, OSError):
                    doc_text = ""
                if parse_numbers(doc_text):
                    buf_path = HERE / f".upload_buf_{sender['id']}.txt"
                    buf_path.write_text(doc_text, encoding="utf-8")
                    payload = {"step": "service", "buf_file": str(buf_path), "file_name": orig_name}
                    set_state(conn, sender["id"], "up_flow", payload)
                    prompt_t, prompt_kb = _up_service_prompt(conn, payload)
                    return tg.send(chat_id, f"{emo('ok')}  Number file received!\n\n" + prompt_t, prompt_kb)
    if doc and state in {"cn_add", "cn_up", "cn_extra", "up_flow"}:
        orig_name = (doc.get("file_name") or "").strip()[:120]
        name = orig_name.lower()
        if doc.get("file_size", 0) > 1_500_000:
            return tg.send(chat_id, "That file is too large.", kb_cancel("a:numbers"))
        if name and not name.endswith((".txt", ".csv", ".text")):
            return tg.send(chat_id, "Send a .txt file, or paste the numbers.", kb_cancel("a:numbers"))
        info = tg.call("getFile", {"file_id": doc.get("file_id")})
        path = ((info.get("result") or {}).get("file_path") or "")
        if not info.get("ok") or not path or ".." in path or path.startswith(("/", "\\")):
            return tg.send(chat_id, "Could not read that file.", kb_cancel("a:numbers"))
        url = f"https://api.telegram.org/file/bot{tg.token}/{path}"
        try:
            with urllib.request.urlopen(url, timeout=20, context=tg.ctx) as res:
                text = res.read(1_500_000).decode("utf-8", "replace")
        except (TimeoutError, urllib.error.URLError, OSError):
            return tg.send(chat_id, "Could not read that file.", kb_cancel("a:numbers"))
        payload = dict(payload or {})
        if orig_name:
            payload["file_name"] = orig_name
        if state == "up_flow" and payload.get("step") != "upload":
            buf_path = HERE / f".upload_buf_{sender['id']}.txt"
            buf_path.write_text(text, encoding="utf-8")
            payload["buf_file"] = str(buf_path)
            set_state(conn, sender["id"], "up_flow", payload)
            return tg.send(chat_id, "File saved for this upload. Please answer the prompt above.", kb_cancel("a:numbers"))
        tg.send(chat_id, "File received. Saving numbers…")
    if state != "idle":
        sticker = msg.get("sticker") or {}
        sticker_id = str(sticker.get("custom_emoji_id") or "")
        if not text and sticker.get("emoji"):
            text = str(sticker.get("emoji"))
        if state in {"set_backup_chat", "set_wd_chat", "set_rec_chat", "add_channel", "add_channel_id", "set_otp_group"} and not text.startswith("/"):
            fwd_chat = msg.get("forward_from_chat") or ((msg.get("forward_origin") or {}).get("chat")) or {}
            if fwd_chat.get("id"):
                payload = dict(payload or {})
                payload["fwd_chat"] = fwd_chat
                if not text:
                    text = str(fwd_chat["id"])
        return on_type(conn, tg, user, chat_id, text, state, payload, sender["id"], msg.get("entities") or msg.get("caption_entities") or [], sticker_id, msg.get("message_id") or 0)
    if text in (OTP_BTN, _smallcaps(OTP_BTN), _with_emoji(OTP_BTN, ICONS["chart"][1]), _with_emoji(_smallcaps(OTP_BTN), ICONS["chart"][1])):
        clear_state(conn, sender["id"])
        if setting(conn, "otp_dl", "0") != "1":
            return tg.send(chat_id, "Today's OTP download is turned off.", kb_user(conn, sender["id"]))
        locked = setting(conn, "panel_locked") == "1" and not is_admin(conn, sender["id"])
        if user["status"] == "blocked" or locked:
            return tg.send(chat_id, home_screen(conn, user), kb_user(conn, sender["id"]))
        filename, body, count = today_otp_file(conn, user)
        if not count:
            return tg.send(chat_id, "No OTP numbers for today.", kb_user(conn, sender["id"]))
        sent = tg.send_file(chat_id, filename, body, f"Today's OTP  ·  {count}", XLSX)
        if not sent.get("ok"):
            return tg.send(chat_id, "Could not send the file. Try again.", kb_user(conn, sender["id"]))
        return
    if text in (REF_BTN, _smallcaps(REF_BTN), _with_emoji(REF_BTN, ICONS["people"][1]), _with_emoji(_smallcaps(REF_BTN), ICONS["people"][1])):
        clear_state(conn, sender["id"])
        if setting(conn, "ref_on", "1") != "1":
            return tg.send(chat_id, "Referral program is currently turned off.", kb_user(conn, sender["id"]))
        if needs_join(conn, tg, sender["id"]):
            return tg.send(chat_id, join_text(conn), join_kb(conn))
        text_out, markup = referral_view(conn, user, tg)
        return tg.send(chat_id, text_out, markup)
    menu = {}
    for item in load_menu(conn):
        if not item.get("enabled", True):
            continue
        menu[item["label"]] = item["go"]
        menu[_smallcaps(item["label"])] = item["go"]
        menu[_with_emoji(item["label"], _fb_for(item["icon"]))] = item["go"]
        menu[_with_emoji(_smallcaps(item["label"]), _fb_for(item["icon"]))] = item["go"]
    if needs_join(conn, tg, sender["id"]):
        return tg.send(chat_id, join_text(conn), join_kb(conn))
    if text in menu:
        clear_state(conn, sender["id"])
        return open_user(conn, tg, user, chat_id, menu[text])
    if text:
        tg.send(chat_id, home_screen(conn, user), kb_user(conn, sender["id"]))


def on_cb(conn, q, tg):
    sender = q.get("from") or {}
    msg = q.get("message") or {}
    chat = msg.get("chat") or {}
    if sender.get("is_bot"):
        return
    chat_type = chat.get("type")
    data = str(q.get("data") or "")
    if not re.fullmatch(r"[A-Za-z0-9:_+\-.]{1,64}", data):
        return
    chat_id, mid = chat.get("id"), msg.get("message_id")
    if chat_type in {"group", "supergroup"}:
        if data.startswith("wda:"):
            return _handle_group_wd_cb(conn, q, tg, sender, chat_id, mid, data)
        return
    if chat_type not in (None, "private"):
        return
    user = upsert_user(conn, sender)
    if data == "u:joined":
        _drop_join_cache(sender["id"])
        if needs_join(conn, tg, sender["id"], fresh=True):
            tg.answer(q.get("id"), "Join all required channels and OTP group first.")
            return tg.edit(chat_id, mid, join_text(conn), join_kb(conn))
        answer_async(tg.token, q.get("id"))
        tg.edit(chat_id, mid, join_text(conn) + "\n\n" + emo("ok") + "  Joined.")
        return tg.send(chat_id, home_screen(conn, user), kb_user(conn, user["telegram_id"]))
    if needs_join(conn, tg, sender["id"]):
        tg.answer(q.get("id"), "Join all required channels and OTP group first.")
        return tg.edit(chat_id, mid, join_text(conn), join_kb(conn))
    if data.startswith("wda:"):
        return _handle_group_wd_cb(conn, q, tg, sender, chat_id, mid, data)
    answer_async(tg.token, q.get("id"))
    if data.startswith("a:"):
        if not is_admin(conn, sender["id"]):
            return tg.edit(chat_id, mid, "Closed.", kb_back_user())
        return admin_nav(conn, tg, chat_id, mid, data, sender["id"])
    if data not in {"u:wdgo"} and not data.startswith("u:m:"):
        clear_state(conn, sender["id"])
    return user_nav(conn, tg, user, chat_id, mid, data)


def open_user(conn, tg, user, chat_id, data):
    if needs_join(conn, tg, user["telegram_id"]):
        return tg.send(chat_id, join_text(conn), join_kb(conn))
    if data == "u:apps":
        text, markup = service_board(conn)
        return tg.send(chat_id, text, markup)
    if data == "u:live":
        text, markup = live_view(conn, user["id"])
        return tg.send(chat_id, text, markup)
    if data in {"u:acct", "u:wallet"}:
        text, markup = my_account_view(conn, user)
        return tg.send(chat_id, text, markup)
    if data == "u:stats":
        text, markup = report_view(conn, user["id"])
        return tg.send(chat_id, text, markup)
    if data == "u:top":
        text, markup = top_view(conn, "day")
        return tg.send(chat_id, text, markup)
    if data == "u:sup":
        return tg.send(chat_id, *support_view(conn))
    if data == "u:ref":
        if setting(conn, "ref_on", "1") != "1":
            return tg.send(chat_id, "Referral program is currently turned off.", kb_user(conn, user["telegram_id"]))
        text, markup = referral_view(conn, user, tg)
        return tg.send(chat_id, text, markup)
    return tg.send(chat_id, home_screen(conn, user), kb_user(conn, user["telegram_id"]))


def user_nav(conn, tg, user, chat_id, mid, data):
    if user["status"] == "blocked" and data not in {"u:sup", "u:home"}:
        return tg.edit(chat_id, mid, f"Your {BRAND} account is restricted.", kb_back_user())
    if setting(conn, "panel_locked") == "1" and not is_admin(conn, user["telegram_id"]) and data not in {"u:sup", "u:home"}:
        return tg.edit(chat_id, mid, f"🔒 {BRAND} is temporarily locked.", kb_back_user())
    if not (data.startswith("u:cty:") or data.startswith("u:draw:") or data.startswith("u:cc:")):
        drop_vanish(conn, chat_id, mid)
    if data == "u:home":
        return tg.edit(chat_id, mid, home_screen(conn, user), {"inline_keyboard": []})
    if data == "u:top" or data.startswith("u:top:"):
        scope = "week" if data.endswith(":week") else "all" if data.endswith(":all") else "day"
        text, markup = top_view(conn, scope)
        return tg.edit(chat_id, mid, text, markup)
    if data in {"u:acct", "u:wallet"}:
        text, markup = my_account_view(conn, user)
        return tg.edit(chat_id, mid, text, markup)
    if data == "u:ref":
        if setting(conn, "ref_on", "1") != "1":
            return tg.edit(chat_id, mid, "Referral program is currently turned off.", inline([[btn("← My Account", "u:acct", "danger", "cross")]]))
        text, markup = referral_view(conn, user, tg)
        return tg.edit(chat_id, mid, text, markup)
    if data == "u:pays":
        text, markup = pay_methods_view(conn, user)
        return tg.edit(chat_id, mid, text, markup)
    if data.startswith("u:pay:"):
        kind = data.split(":", 2)[2]
        if kind not in PAY_BY:
            return tg.edit(chat_id, mid, "Unknown payment window.", kb_back_user())
        text, markup = pay_window(conn, user, kind)
        return tg.edit(chat_id, mid, text, markup)
    if data.startswith("u:paygo:"):
        kind = data.split(":", 2)[2]
        if kind not in PAY_BY:
            return tg.edit(chat_id, mid, "Unknown payment window.", kb_back_user())
        set_state(conn, user["telegram_id"], f"pay_{kind}", {})
        return tg.edit(chat_id, mid, pay_prompt(kind), kb_cancel(f"u:pay:{kind}"))
    if data.startswith("u:payx:"):
        kind = data.split(":", 2)[2]
        if kind not in PAY_BY:
            return tg.edit(chat_id, mid, "Unknown payment window.", kb_back_user())
        conn.execute("DELETE FROM pay_accounts WHERE user_id=? AND kind=?", (user["id"], kind))
        text, markup = pay_window(conn, user, kind)
        return tg.edit(chat_id, mid, text, markup)
    if data == "u:stats":
        text, markup = report_view(conn, user["id"])
        return tg.edit(chat_id, mid, text, markup)
    if data == "u:rfile":
        filename, body = work_file(conn, user)
        sent = tg.send_file(chat_id, filename, body, "Your work file", XLSX)
        if not sent.get("ok"):
            return tg.edit(chat_id, mid, "Could not send the file. Try again.", inline([[btn("← Statistics", "u:stats", "primary", "traffic")]]))
        text, markup = report_view(conn, user["id"])
        return tg.edit(chat_id, mid, text, markup)
    if data == "u:apps":
        text, markup = service_board(conn)
        return tg.edit(chat_id, mid, text, markup)
    if data.startswith("u:svc:"):
        app_id = int(data.split(":")[-1]) if data.split(":")[-1].isdigit() else 0
        text, markup = country_pick(conn, app_id)
        return tg.edit(chat_id, mid, text, markup)
    if data.startswith("u:cty:") or data.startswith("u:draw:"):
        cid = int(data.split(":")[-1]) if data.split(":")[-1].isdigit() else 0
        if data.startswith("u:draw:"):
            last = int(setting(conn, f"gap:{user['id']}", "0") or 0)
            left = 10 - (int(time.time()) - last)
            if last and left > 0:
                board = assign_board(conn, user, cid)
                note = f"Wait <b>{left}s</b> before you can change the number."
                if board:
                    return tg.edit(chat_id, mid, note + "\n\n" + board[0], board[1])
                return tg.edit(chat_id, mid, note, inline([[btn("← Services", "u:apps", "danger", "cross")]]))
        try:
            board = give_numbers(conn, tg, user, cid)
        except ValueError as exc:
            return tg.edit(chat_id, mid, esc(str(exc)), inline([[btn("← Services", "u:apps", "danger", "cross")]]))
        if not board:
            drop_vanish(conn, chat_id, mid)
            return tg.edit(chat_id, mid, "That country is not available.", inline([[btn("← Services", "u:apps", "danger", "cross")]]))
        arm_vanish(conn, chat_id, mid, user["id"])
        return tg.edit(chat_id, mid, board[0], board[1])
    if data.startswith("u:cc:"):
        cid = int(data.split(":")[-1]) if data.split(":")[-1].isdigit() else 0
        current = setting(conn, f"cc:{user['id']}", "0") == "1"
        set_setting(conn, f"cc:{user['id']}", "0" if current else "1")
        board = assign_board(conn, user, cid)
        if not board:
            text, markup = service_board(conn)
            return tg.edit(chat_id, mid, text, markup)
        return tg.edit(chat_id, mid, board[0], board[1])
    if data == "u:live":
        text, markup = live_view(conn, user["id"])
        return tg.edit(chat_id, mid, text, markup)
    if data == "u:wd":
        if setting(conn, "wd_on", "1") != "1":
            return tg.edit(chat_id, mid, "Withdrawals are turned off.", inline([[btn("← My Account", "u:acct", "danger", "cross")]]))
        return tg.edit(
            chat_id,
            mid,
            "Select withdrawal method:",
            inline([
                [{"text": _smallcaps("Binance"), "callback_data": "u:m:binance", "icon_custom_emoji_id": ICONS["binance"][0], "style": "primary"}],
                [{"text": _smallcaps("Bkash"), "callback_data": "u:m:bkash", "icon_custom_emoji_id": ICONS["bkash"][0], "style": "primary"}],
                [{"text": _smallcaps("Nagad"), "callback_data": "u:m:nagad", "icon_custom_emoji_id": ICONS["nagad"][0], "style": "primary"}],
                [btn("« Back", "u:acct", "danger", "cross")],
            ]),
        )
    if data.startswith("u:m:"):
        kind = data.split(":", 2)[2]
        if kind not in PAY_BY:
            return tg.edit(chat_id, mid, "Unknown withdrawal method.", inline([[btn("Back", "u:wd", "primary", "cross")]]))
        if setting(conn, "wd_on", "1") != "1":
            return tg.edit(chat_id, mid, "Withdrawals are turned off.", inline([[btn("← My Account", "u:acct", "danger", "cross")]]))
        saved = pay_map(conn, user["id"]).get(kind)
        if not saved:
            set_state(conn, user["telegram_id"], f"wd_acct_{kind}", {"method": kind})
            return tg.edit(chat_id, mid, pay_prompt(kind), kb_cancel("u:wd"))
        s = user_stats(conn, user["id"])
        minimum = int(setting(conn, "min_payout_micro", "50000000"))
        if s["balance_micro"] < minimum:
            return tg.edit(
                chat_id,
                mid,
                f"{emo(PAY_BY[kind]['icon'])}  <b>{PAY_BY[kind]['title']}</b>\n"
                "┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
                f"Account: <code>{esc(saved)}</code>\n"
                f"Available: <b>{format_usd(s['balance_micro'])}</b>\n"
                f"Minimum: <b>{format_usd(minimum)}</b>\n\n"
                f"Reach at least <b>{format_usd(minimum)}</b> to request a withdrawal.",
                inline([
                    [btn("Change Account", f"u:paygo:{kind}", "primary", "pen"), btn("History", "u:hist", "primary", "chart")],
                    [{"text": "Back", "callback_data": "u:wd", "style": "primary"}],
                ]),
            )
        set_state(conn, user["telegram_id"], "wd_amount", {"method": kind})
        return tg.edit(
            chat_id,
            mid,
            f"{emo(PAY_BY[kind]['icon'])}  <b>{PAY_BY[kind]['title']}</b>\n"
            "┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
            f"Account: <code>{esc(saved)}</code>\n"
            f"Available: <b>{format_usd(s['balance_micro'])}</b>\n"
            f"Minimum: <b>{format_usd(minimum)}</b>\n\n"
            f"Send the amount to withdraw.\nExample  <b>{max(1, minimum // MICRO)}</b>",
            inline([
                [btn("Change Account", f"u:paygo:{kind}", "primary", "pen")],
                [btn("Cancel", "u:wd", "danger", "cross")],
            ]),
        )
    if data == "u:wdgo":
        state, payload = get_state(conn, user["telegram_id"])
        if state != "wd_confirm":
            return tg.edit(chat_id, mid, "This confirmation expired.", inline([[btn("Withdraw", "u:wd", "success", "cash")]]))
        try:
            kind = payload.get("method")
            saved = pay_map(conn, user["id"]).get(kind)
            if kind not in PAY_BY or not saved:
                raise ValueError("Add that payment method first.")
            payout, replay = request_payout(conn, user, payload["amount_micro"], PAY_BY[kind]["title"], saved, f"tg:{user['telegram_id']}:{payload['token']}")
        except ValueError as exc:
            clear_state(conn, user["telegram_id"])
            return tg.edit(chat_id, mid, esc(str(exc)), inline([[btn("← My Account", "u:acct", "danger", "cross")]]))
        clear_state(conn, user["telegram_id"])
        try:
            tk_rate = float(setting(conn, "tk_rate", "125") or 125)
        except ValueError:
            tk_rate = 125.0
        if not replay:
            try:
                note_text = _wd_group_card_text(conn, payout, user, tk_rate)
                wd_markup = _wd_group_kb(payout["id"])
                wd_chat = setting(conn, "wd_chat", "").strip()
                sent_to_group = False
                if re.fullmatch(r"-?\d{6,20}", wd_chat):
                    res = tg.send(wd_chat, note_text, wd_markup)
                    if res.get("ok"):
                        sent_to_group = True
                        sent_mid = (res.get("result") or {}).get("message_id")
                        if sent_mid:
                            conn.execute("UPDATE payouts SET admin_note=? WHERE id=?", (f"wdmsg:{wd_chat}:{sent_mid}", payout["id"]))
                if not sent_to_group:
                    for row in conn.execute("SELECT telegram_id FROM admins"):
                        tg.send(row["telegram_id"], note_text, wd_markup)
            except Exception:
                pass
        lead = "⚠️ <b>Request Already Submitted</b>" if replay else f"{emo('ok')} <b>WITHDRAWAL REQUEST SUBMITTED</b>"
        stamp_bd = datetime.now(BD).strftime("%Y-%m-%d %H:%M")
        req_text = (
            f"{lead}\n"
            "───────────────────\n"
            f"🧾 <b>Track ID:</b> <code>#{esc(payout['public_id'])}</code>\n"
            f"💰 <b>Amount:</b> <b>{format_usd(payout['amount_micro'])}</b> ({_format_tk(payout['amount_micro'], tk_rate)} TK)\n"
            f"🏦 <b>Method:</b> <b>{esc(payout['method'])}</b>\n"
            f"📥 <b>Account:</b> <code>{esc(payout['address'])}</code>\n"
            f"📌 <b>Status:</b> {STATUS[payout['status']]}\n"
            f"🕒 <b>Time:</b> {stamp_bd}\n"
            "───────────────────\n"
            "<i>You will be notified here as soon as admin reviews your request.</i>"
        )
        return tg.edit(
            chat_id,
            mid,
            req_text,
            inline([
                [btn("Payout History", "u:hist", "primary", "chart")],
                [btn("← My Account", "u:acct", "danger", "cross")],
            ]),
        )
    if data == "u:hist":
        rows = conn.execute("SELECT * FROM payouts WHERE user_id=? ORDER BY id DESC LIMIT 6", (user["id"],)).fetchall()
        text = "📜 <b>Payout History</b>\n\nNo payouts yet." if not rows else "📜 <b>Payout History</b>\n\n" + "\n".join(
            f"<b>#{esc(r['public_id'])}</b>\n{format_usd(r['amount_micro'])}\n{esc(r['method'])}\n{STATUS[r['status']]}\n" for r in rows
        )
        return tg.edit(chat_id, mid, text, inline([[btn("← Withdraw", "u:wd", "success", "cash"), btn("← My Account", "u:acct", "danger", "cross")]]))
    if data == "u:sup":
        text, markup = support_view(conn)
        return tg.edit(chat_id, mid, text, markup)
    return tg.edit(chat_id, mid, home_screen(conn, user), {"inline_keyboard": []})


def _dial_from_iso(iso):
    iso = str(iso or "").upper()
    if not iso:
        return ""
    for prefix, code in _DIAL_ISO.items():
        if code == iso:
            return prefix
    return ""


def _up_service_prompt(conn, payload):
    cid = int(payload.get("cid") or 0)
    apps = conn.execute("SELECT id, name, icon FROM applications ORDER BY sort_order, id").fetchall()
    buttons = []
    if cid:
        cur_c = country_row(conn, cid)
        if cur_c:
            buttons.append([btn(f"Keep: {cur_c['app_name']}", f"a:upsvc:{cur_c['application_id']}", "success", "ok")])
    row_btns = []
    for app in apps:
        if cid and cur_c and int(app["id"]) == int(cur_c["application_id"]):
            continue
        icon = app["icon"] if str(app["icon"]).isdigit() else "phone"
        row_btns.append(btn(app["name"][:24], f"a:upsvc:{app['id']}", "primary", icon))
        if len(row_btns) == 2:
            buttons.append(row_btns)
            row_btns = []
    if row_btns:
        buttons.append(row_btns)
    back = f"a:c:{cid}" if cid else "a:numbers"
    buttons.append([btn("Cancel", back, "danger", "cross")])
    head = f"{emo('phone')}  <b>Select Service</b>"
    if cid and cur_c:
        head += f"\nUploading for: <b>{esc(cur_c['name'])}</b>"
    text = (
        f"{head}\n"
        "┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
        "Which <b>Service</b> do you want to upload numbers to?\n"
        "Tap a service below, or type a service name (e.g. <b>WhatsApp</b>, <b>TikTok</b>):"
    )
    return text, inline(buttons)


def _up_country_prompt(conn, app):
    rows = conn.execute("SELECT id, name, icon FROM countries WHERE application_id=? ORDER BY id DESC", (app["id"],)).fetchall()
    buttons = []
    row_btns = []
    for r in rows[:20]:
        icon = r["icon"] if str(r["icon"]).isdigit() else "phone"
        row_btns.append(btn(r["name"][:24], f"a:upcty:{r['id']}", "primary", icon))
        if len(row_btns) == 2:
            buttons.append(row_btns)
            row_btns = []
    if row_btns:
        buttons.append(row_btns)
    buttons.append([btn("Cancel", "a:numbers", "danger", "cross")])
    text = (
        f"{emo('globe')}  <b>Select Country · {esc(app['name'])}</b>\n"
        "┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
        "Tap an existing country below, or type a new country name (e.g. <b>Bangladesh</b>, <b>Germany</b>):"
    )
    return text, inline(buttons)


def _up_rate_prompt(app_name, country_name, back="a:numbers"):
    return (
        f"{emo('cash')}  <b>OTP Rate · {esc(app_name)} · {esc(country_name)}</b>\n"
        "┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
        "How much <b>OTP Rate ($)</b> should this upload pay per OTP?\n"
        "Example: <b>0.045</b> or <b>0.01</b>"
    ), kb_cancel(back)


def _up_draw_count_prompt(app_name, country_name, back="a:numbers"):
    text = (
        f"{emo('sim')}  <b>Numbers Per User · {esc(app_name)} · {esc(country_name)}</b>\n"
        "┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
        "How many numbers should a user get at once in <b>Get Number</b>?\n"
        "Tap a number below or type any count (<b>1</b> to <b>20</b>):"
    )
    markup = inline([
        [btn("1", "a:upcnt:1", "primary", "sim"), btn("2", "a:upcnt:2", "primary", "sim"), btn("3", "a:upcnt:3", "primary", "sim"), btn("4", "a:upcnt:4", "primary", "sim"), btn("5", "a:upcnt:5", "primary", "sim")],
        [btn("Cancel", back, "danger", "cross")],
    ])
    return text, markup


def _finish_up_flow_to_upload(conn, tg, chat_id, tid, payload):
    cid = int(payload.get("target_cid") or payload.get("cid") or 0)
    rate_micro = int(payload.get("rate_micro") or 0)
    draw_cnt = max(1, min(20, int(payload.get("draw_count") or 1)))
    conn.execute("UPDATE countries SET rate_micro=?, draw_count=? WHERE id=?", (rate_micro, draw_cnt, cid))
    buf_path = str(payload.get("buf_file") or "").strip()
    if buf_path and Path(buf_path).exists():
        raw_text = Path(buf_path).read_text(encoding="utf-8", errors="replace")
        try:
            Path(buf_path).unlink()
        except OSError:
            pass
        payload.pop("buf_file", None)
        payload["step"] = "upload"
        payload["id"] = cid
        set_state(conn, tid, "up_flow", payload)
        return take_upload(conn, tg, chat_id, tid, raw_text, "up_flow", payload)
    payload["step"] = "upload"
    payload["id"] = cid
    set_state(conn, tid, "up_flow", payload)
    return tg.send(chat_id, upload_prompt(conn, cid), kb_cancel(f"a:c:{cid}"))


def admin_nav(conn, tg, chat_id, mid, data, admin_tid):
    if not data.startswith(("a:tm:", "a:tpm", "a:tnow", "a:tgo", "a:pbcgo", "a:upsvc:", "a:upcty:", "a:upcnt:")):
        clear_state(conn, admin_tid)
    if data == "a:home":
        return tg.edit(chat_id, mid, admin_home_text(conn), kb_admin(conn))
    if data == "a:tbal":
        text, markup = total_balance_view(conn)
        return tg.edit(chat_id, mid, text, markup)
    if data == "a:close":
        owner = one(conn, "SELECT * FROM users WHERE telegram_id=?", (str(admin_tid),))
        text = home_screen(conn, owner) if owner else "Board closed."
        return tg.edit(chat_id, mid, text, {"inline_keyboard": []})
    if data == "a:lock":
        set_setting(conn, "panel_locked", "0" if setting(conn, "panel_locked") == "1" else "1")
        return tg.edit(chat_id, mid, admin_home_text(conn), kb_admin(conn))
    if data == "a:numbers":
        text, markup = numbers_board(conn)
        return tg.edit(chat_id, mid, text, markup)
    if data == "a:wall":
        conn.execute("DELETE FROM numbers")
        text, markup = numbers_board(conn)
        return tg.edit(chat_id, mid, text, markup)
    if data == "a:upnew":
        buf_old = HERE / f".upload_buf_{admin_tid}.txt"
        if buf_old.exists():
            try:
                buf_old.unlink()
            except OSError:
                pass
        payload = {"step": "service"}
        set_state(conn, admin_tid, "up_flow", payload)
        text, markup = _up_service_prompt(conn, payload)
        return tg.edit(chat_id, mid, text, markup)
    if data.startswith("a:upsvc:"):
        app_id_s = data.split(":")[-1]
        app = one(conn, "SELECT * FROM applications WHERE id=?", (int(app_id_s),)) if app_id_s.isdigit() else None
        if not app:
            text, markup = numbers_board(conn)
            return tg.edit(chat_id, mid, text, markup)
        st, payload = get_state(conn, admin_tid)
        payload = dict(payload or {}) if st == "up_flow" else {}
        payload["app_id"] = int(app["id"])
        payload["app_name"] = app["name"]
        cid = int(payload.get("cid") or 0)
        if cid:
            src_c = country_row(conn, cid)
            if not src_c:
                clear_state(conn, admin_tid)
                text, markup = numbers_board(conn)
                return tg.edit(chat_id, mid, text, markup)
            if int(src_c["application_id"]) == int(app["id"]):
                target = src_c
            else:
                target = one(conn, "SELECT * FROM countries WHERE application_id=? AND lower(name)=lower(?)", (app["id"], src_c["name"]))
                if not target:
                    cur = conn.execute(
                        "INSERT INTO countries(application_id,name,dial,prefix,rate_micro,draw_count,is_active,show_cc,icon,created_at) VALUES(?,?,?,?,0,1,1,1,?,?)",
                        (int(app["id"]), src_c["name"], src_c["dial"], src_c["prefix"], src_c["icon"], now()),
                    )
                    target = one(conn, "SELECT * FROM countries WHERE id=?", (cur.lastrowid,))
            payload["target_cid"] = int(target["id"])
            payload["country_name"] = target["name"]
            payload["step"] = "rate"
            set_state(conn, admin_tid, "up_flow", payload)
            t, kb = _up_rate_prompt(app["name"], target["name"], f"a:c:{cid}")
            return tg.edit(chat_id, mid, t, kb)
        payload["step"] = "country"
        set_state(conn, admin_tid, "up_flow", payload)
        t, kb = _up_country_prompt(conn, app)
        return tg.edit(chat_id, mid, t, kb)
    if data.startswith("a:upcty:"):
        cid_s = data.split(":")[-1]
        c_row = country_row(conn, int(cid_s)) if cid_s.isdigit() else None
        if not c_row:
            clear_state(conn, admin_tid)
            text, markup = numbers_board(conn)
            return tg.edit(chat_id, mid, text, markup)
        st, payload = get_state(conn, admin_tid)
        payload = dict(payload or {}) if st == "up_flow" else {}
        payload["target_cid"] = int(c_row["id"])
        payload["app_id"] = int(c_row["application_id"])
        payload["app_name"] = c_row["app_name"]
        payload["country_name"] = c_row["name"]
        payload["step"] = "rate"
        set_state(conn, admin_tid, "up_flow", payload)
        t, kb = _up_rate_prompt(c_row["app_name"], c_row["name"], "a:numbers")
        return tg.edit(chat_id, mid, t, kb)
    if data.startswith("a:upcnt:"):
        cnt_s = data.split(":")[-1]
        st, payload = get_state(conn, admin_tid)
        if st != "up_flow" or payload.get("step") != "draw_count" or not cnt_s.isdigit():
            clear_state(conn, admin_tid)
            text, markup = numbers_board(conn)
            return tg.edit(chat_id, mid, text, markup)
        cnt = max(1, min(20, int(cnt_s)))
        payload = dict(payload)
        payload["draw_count"] = cnt
        cid = int(payload.get("target_cid") or payload.get("cid") or 0)
        rate_micro = int(payload.get("rate_micro") or 0)
        conn.execute("UPDATE countries SET rate_micro=?, draw_count=? WHERE id=?", (rate_micro, cnt, cid))
        buf_path = str(payload.get("buf_file") or "").strip()
        if buf_path and Path(buf_path).exists():
            raw_text = Path(buf_path).read_text(encoding="utf-8", errors="replace")
            try:
                Path(buf_path).unlink()
            except OSError:
                pass
            payload.pop("buf_file", None)
            payload["step"] = "upload"
            payload["id"] = cid
            set_state(conn, admin_tid, "up_flow", payload)
            tg.edit(chat_id, mid, f"{emo('ok')}  Uploading numbers…")
            return take_upload(conn, tg, chat_id, admin_tid, raw_text, "up_flow", payload)
        payload["step"] = "upload"
        payload["id"] = cid
        set_state(conn, admin_tid, "up_flow", payload)
        return tg.edit(chat_id, mid, upload_prompt(conn, cid), kb_cancel(f"a:c:{cid}"))
    if data == "a:cadd" or data.startswith("a:cadd:"):
        app_id = data.split(":")[-1] if data.startswith("a:cadd:") and data.split(":")[-1].isdigit() else ""
        set_state(conn, admin_tid, "cn_add", {"step": "name" if app_id else "service", "app": app_id})
        ask = "Send the country name.\nExample <b>Bangladesh</b>." if app_id else "Send the application name.\nExample <b>WhatsApp</b>."
        return tg.edit(chat_id, mid, f"{emo('plus')}  <b>New Country</b>\n┈┈┈┈┈┈┈┈┈┈┈┈┈\n{ask}", kb_cancel("a:numbers" if not app_id else f"a:n:{app_id}"))
    if data.startswith("a:cup:"):
        cid = data.split(":")[-1]
        if not cid.isdigit() or not one(conn, "SELECT id FROM countries WHERE id=?", (int(cid),)):
            text, markup = numbers_board(conn)
            return tg.edit(chat_id, mid, text, markup)
        buf_old = HERE / f".upload_buf_{admin_tid}.txt"
        if buf_old.exists():
            try:
                buf_old.unlink()
            except OSError:
                pass
        payload = {"step": "service", "cid": int(cid)}
        set_state(conn, admin_tid, "up_flow", payload)
        text, markup = _up_service_prompt(conn, payload)
        return tg.edit(chat_id, mid, text, markup)
    if data.startswith("a:cdc:"):
        cid = data.split(":")[-1]
        set_state(conn, admin_tid, "cn_draw_count", {"id": int(cid) if cid.isdigit() else 0})
        return tg.edit(chat_id, mid, "Send how many numbers a user gets at once (<b>1</b> to <b>20</b>). Example: <b>1</b> or <b>4</b>.", kb_cancel(f"a:c:{cid}"))
    if data == "a:jobs":
        text, markup = jobs_board(conn)
        return tg.edit(chat_id, mid, text, markup)
    if data == "a:logos":
        text, markup = logos_board(conn)
        return tg.edit(chat_id, mid, text, markup)
    if data == "a:lgn":
        set_state(conn, admin_tid, "app_make", {"step": "name"})
        return tg.edit(chat_id, mid, "Send the service name.\nExample <b>WhatsApp</b>.", kb_cancel("a:logos"))
    if data.startswith("a:lg:"):
        app_id = int(data.split(":")[-1]) if data.split(":")[-1].isdigit() else 0
        set_state(conn, admin_tid, "app_logo", {"id": app_id})
        return tg.edit(chat_id, mid, "Send the service premium sticker.", kb_cancel("a:logos"))
    if data.startswith("a:jnow:"):
        job_id = int(data.split(":")[-1]) if data.split(":")[-1].isdigit() else 0
        job = one(conn, "SELECT * FROM schedules WHERE id=? AND status='pending'", (job_id,))
        if job:
            conn.execute("UPDATE schedules SET run_at=? WHERE id=?", (now(), job_id))
            run_due(conn, tg)
        text, markup = jobs_board(conn)
        return tg.edit(chat_id, mid, text, markup)
    if data.startswith("a:jcx:"):
        job_id = int(data.split(":")[-1]) if data.split(":")[-1].isdigit() else 0
        job = one(conn, "SELECT * FROM schedules WHERE id=? AND status='pending'", (job_id,))
        if job:
            conn.execute("UPDATE schedules SET status='cancelled' WHERE id=?", (job_id,))
            if job["kind"] == "publish":
                release_draft(conn, job["country_id"])
        text, markup = jobs_board(conn)
        return tg.edit(chat_id, mid, text, markup)
    if data.startswith("a:pub:"):
        cid = int(data.split(":")[-1]) if data.split(":")[-1].isdigit() else 0
        row = country_row(conn, cid)
        if not row:
            text, markup = numbers_board(conn)
            return tg.edit(chat_id, mid, text, markup)
        lines = [
            f"{emo('cal')}  <b>Schedule</b>",
            "┈┈┈┈┈┈┈┈┈┈┈┈┈",
            f"<b>{esc(row['name'])}</b>  ·  {esc(row['app_name'])}",
            f"Stock  ·  <b>{format_count(row['stock'])}</b>",
            "Choose the stock, then pick the time.",
        ]
        keys = []
        if row["stock"]:
            keys.append([btn(f"Schedule this stock  ·  {row['stock']}", f"a:use:{cid}", "success", "cal")])
        keys.append([btn("Add numbers", f"a:ex:{cid}", "primary", "plus")])
        keys.append([btn("Schedules", "a:jobs", "primary", "cal")])
        keys.append([btn("← Country", f"a:c:{cid}", "danger", "cross")])
        return tg.edit(chat_id, mid, "\n".join(lines), inline(keys))
    if data.startswith("a:use:"):
        cid = int(data.split(":")[-1]) if data.split(":")[-1].isdigit() else 0
        changed = conn.execute(
            "UPDATE numbers SET held=1 WHERE country_id=? AND is_active=1 AND COALESCE(held,0)=0",
            (cid,),
        ).rowcount
        if not changed:
            return tg.edit(chat_id, mid, "No free stock to hold.", kb_cancel(f"a:c:{cid}"))
        payload = {"id": cid, **fresh_clock()}
        set_state(conn, admin_tid, "cn_time", payload)
        text, markup = time_view(payload)
        return tg.edit(chat_id, mid, text, markup)
    if data.startswith("a:ex:"):
        cid = int(data.split(":")[-1]) if data.split(":")[-1].isdigit() else 0
        set_state(conn, admin_tid, "cn_extra", {"id": cid})
        return tg.edit(chat_id, mid, "Send the extra numbers, one per line, or a .txt file.\nThey stay off Get Number until you pick a time.\nType <b>cancel</b> to stop.", kb_cancel(f"a:pub:{cid}"))
    if data.startswith(("a:tm:", "a:tpm", "a:tnow", "a:tgo")):
        state, payload = get_state(conn, admin_tid)
        if state != "cn_time":
            return tg.edit(chat_id, mid, "Pick the stock first.", kb_cancel("a:numbers"))
        if data.startswith("a:tm:"):
            mins = int(data.split(":")[-1]) if data.split(":")[-1].isdigit() else 15
            dt = bd_now() + timedelta(minutes=mins)
            payload.update(hour=dt.hour, minute=dt.minute, off=0 if dt.date() == bd_now().date() else 1)
        elif data == "a:tpm":
            payload.update(hour=20, minute=0, off=0 if bd_now().hour < 20 else 1)
        elif data == "a:tnow":
            cid = int(payload.get("id") or 0)
            conn.execute("UPDATE numbers SET held=0 WHERE country_id=? AND held=1", (cid,))
            conn.execute("UPDATE countries SET is_active=1 WHERE id=?", (cid,))
            clear_state(conn, admin_tid)
            board = country_board(conn, cid)
            text, markup = board if board else numbers_board(conn)
            return tg.edit(chat_id, mid, text, markup)
        else:
            cid = int(payload.get("id") or 0)
            dt = publish_dt(payload)
            run_at = dt.astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
            held = int(one(conn, "SELECT COUNT(*) n FROM numbers WHERE country_id=? AND held=1", (cid,))["n"])
            conn.execute(
                "INSERT INTO schedules(country_id,kind,run_at,status,note,created_at) VALUES(?,?,?,'pending',?,?)",
                (cid, "publish", run_at, str(held), now()),
            )
            clear_state(conn, admin_tid)
            label = dt.strftime("%I:%M %p").lstrip("0")
            return tg.edit(
                chat_id,
                mid,
                f"{emo('ok')}  <b>Publish set</b>\n┈┈┈┈┈┈┈┈┈┈┈┈┈\n<b>{held}</b> numbers go live at <b>{label}</b> Bangladesh.",
                inline([[btn("Schedules", "a:jobs", "primary", "cal")], [btn("← Country", f"a:c:{cid}", "danger", "cross")]]),
            )
        set_state(conn, admin_tid, "cn_time", payload)
        text, markup = time_view(payload)
        return tg.edit(chat_id, mid, text, markup)
    if data.startswith("a:ah:"):
        cid = int(data.split(":")[-1]) if data.split(":")[-1].isdigit() else 0
        board = hide_board(conn, cid)
        if not board:
            text, markup = numbers_board(conn)
            return tg.edit(chat_id, mid, text, markup)
        return tg.edit(chat_id, mid, board[0], board[1])
    if data.startswith("a:aw:"):
        parts = data.split(":")
        if len(parts) != 4 or not all(p.isdigit() for p in parts[1:]):
            text, markup = numbers_board(conn)
            return tg.edit(chat_id, mid, text, markup)
        cid, start_h, end_h = int(parts[1]), int(parts[2]), int(parts[3])
        hide_at = queue_hide(conn, cid, start_h, end_h)
        return tg.edit(
            chat_id,
            mid,
            f"{emo('ok')}  <b>Auto Hide set</b>\n┈┈┈┈┈┈┈┈┈┈┈┈┈\nHides at <b>{hide_at.strftime('%I:%M %p').lstrip('0')}</b> Bangladesh.",
            inline([[btn("Schedules", "a:jobs", "primary", "cal")], [btn("← Country", f"a:c:{cid}", "danger", "cross")]]),
        )
    if data.startswith("a:ahc:"):
        cid = int(data.split(":")[-1]) if data.split(":")[-1].isdigit() else 0
        set_state(conn, admin_tid, "ah_custom", {"id": cid})
        return tg.edit(chat_id, mid, "Send a window, example <b>6:00-7:00</b>.\nType <b>cancel</b> to stop.", kb_cancel(f"a:ah:{cid}"))
    if data.startswith("a:fg:"):
        cid = int(data.split(":")[-1]) if data.split(":")[-1].isdigit() else 0
        set_state(conn, admin_tid, "cn_flag", {"id": cid})
        return tg.edit(chat_id, mid, "Send a premium flag sticker, a normal flag emoji, or <b>skip</b>.", kb_cancel(f"a:c:{cid}"))
    if data.startswith("a:ct:"):
        cid = int(data.split(":")[-1]) if data.split(":")[-1].isdigit() else 0
        row = one(conn, "SELECT is_active FROM countries WHERE id=?", (cid,))
        if row:
            conn.execute("UPDATE countries SET is_active=? WHERE id=?", (0 if row["is_active"] else 1, cid))
        board = country_board(conn, cid)
        if not board:
            text, markup = numbers_board(conn)
            return tg.edit(chat_id, mid, text, markup)
        return tg.edit(chat_id, mid, board[0], board[1])
    if data.startswith("a:cc:"):
        cid = int(data.split(":")[-1]) if data.split(":")[-1].isdigit() else 0
        row = one(conn, "SELECT show_cc FROM countries WHERE id=?", (cid,))
        if row:
            conn.execute("UPDATE countries SET show_cc=? WHERE id=?", (0 if row["show_cc"] else 1, cid))
        board = country_board(conn, cid)
        if not board:
            text, markup = numbers_board(conn)
            return tg.edit(chat_id, mid, text, markup)
        return tg.edit(chat_id, mid, board[0], board[1])
    if data.startswith("a:cp:"):
        cid = data.split(":")[-1]
        set_state(conn, admin_tid, "cn_rate", {"id": int(cid) if cid.isdigit() else 0})
        return tg.edit(chat_id, mid, "Send the OTP payout, example <b>0.045</b>.", kb_cancel(f"a:c:{cid}"))
    if data.startswith("a:ck:"):
        cid = data.split(":")[-1]
        set_state(conn, admin_tid, "cn_dial", {"id": int(cid) if cid.isdigit() else 0})
        return tg.edit(chat_id, mid, "Send the dial code, example <b>880</b>.\nOr <b>skip</b> to clear.", kb_cancel(f"a:c:{cid}"))
    if data.startswith("a:pfx:"):
        cid = data.split(":")[-1]
        set_state(conn, admin_tid, "cn_pfx", {"id": int(cid) if cid.isdigit() else 0})
        return tg.edit(chat_id, mid, "Send the number prefix, example <b>63</b>.\nType <b>free</b> to accept every number.", kb_cancel(f"a:c:{cid}"))
    if data.startswith("a:cm:"):
        cid = data.split(":")[-1]
        set_state(conn, admin_tid, "cn_name", {"id": int(cid) if cid.isdigit() else 0})
        return tg.edit(chat_id, mid, "Send the country name.", kb_cancel(f"a:c:{cid}"))
    if data.startswith("a:cl:"):
        cid = int(data.split(":")[-1]) if data.split(":")[-1].isdigit() else 0
        board = country_numbers(conn, cid)
        if not board:
            text, markup = numbers_board(conn)
            return tg.edit(chat_id, mid, text, markup)
        return tg.edit(chat_id, mid, board[0], board[1])
    if data.startswith("a:cph:"):
        num_id = int(data.split(":")[-1]) if data.split(":")[-1].isdigit() else 0
        row = one(conn, "SELECT country_id FROM numbers WHERE id=?", (num_id,))
        conn.execute("DELETE FROM numbers WHERE id=?", (num_id,))
        if not row:
            text, markup = numbers_board(conn)
            return tg.edit(chat_id, mid, text, markup)
        board = country_numbers(conn, row["country_id"])
        return tg.edit(chat_id, mid, board[0], board[1])
    if data.startswith("a:cwa:"):
        cid = int(data.split(":")[-1]) if data.split(":")[-1].isdigit() else 0
        conn.execute("DELETE FROM numbers WHERE country_id=?", (cid,))
        board = country_numbers(conn, cid)
        if not board:
            text, markup = numbers_board(conn)
            return tg.edit(chat_id, mid, text, markup)
        return tg.edit(chat_id, mid, board[0], board[1])
    if data.startswith("a:ax:") or data.startswith("a:lx:"):
        app_id = int(data.split(":")[-1]) if data.split(":")[-1].isdigit() else 0
        drop_app(conn, app_id)
        board = logos_board(conn) if data.startswith("a:lx:") else numbers_board(conn)
        return tg.edit(chat_id, mid, board[0], board[1])
    if data.startswith("a:cx:"):
        cid = int(data.split(":")[-1]) if data.split(":")[-1].isdigit() else 0
        row = one(conn, "SELECT application_id FROM countries WHERE id=?", (cid,))
        conn.execute("DELETE FROM numbers WHERE country_id=?", (cid,))
        conn.execute("DELETE FROM countries WHERE id=?", (cid,))
        if not row:
            text, markup = numbers_board(conn)
            return tg.edit(chat_id, mid, text, markup)
        board = app_board(conn, row["application_id"])
        text, markup = board if board else numbers_board(conn)
        return tg.edit(chat_id, mid, text, markup)
    if data.startswith("a:c:"):
        cid = int(data.split(":")[-1]) if data.split(":")[-1].isdigit() else 0
        if cid:
            release_draft(conn, cid)
        board = country_board(conn, cid)
        if not board:
            text, markup = numbers_board(conn)
            return tg.edit(chat_id, mid, text, markup)
        return tg.edit(chat_id, mid, board[0], board[1])
    if data.startswith("a:n:"):
        app_id = int(data.split(":")[-1]) if data.split(":")[-1].isdigit() else 0
        board = app_board(conn, app_id)
        if not board:
            text, markup = numbers_board(conn)
            return tg.edit(chat_id, mid, text, markup)
        text, markup = board
        return tg.edit(chat_id, mid, text, markup)
    if data == "a:sched" or data == "a:auto":
        on = setting(conn, "auto_on", "0") == "1"
        every = setting(conn, "auto_every", "60")
        text = (
            f"{emo('live')}  <b>Auto Broadcast</b>\n┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
            f"Status · <b>{'ON' if on else 'OFF'}</b>\n"
            f"Every · <b>{esc(every)} min</b>\n"
            f"Message · {esc(setting(conn, 'auto_text', '')[:180] or '—')}"
        )
        return tg.edit(chat_id, mid, text, inline([
            [btn("ON" if not on else "OFF", "a:autotog", "success" if not on else "danger", "crown")],
            [btn("Set Message", "a:automsg", "primary", "mail"), btn("Set Minutes", "a:automin", "primary", "cal")],
            [btn("← Back", "a:close", "danger", "cross")],
        ]))
    if data == "a:autotog":
        set_setting(conn, "auto_on", "0" if setting(conn, "auto_on", "0") == "1" else "1")
        return admin_nav(conn, tg, chat_id, mid, "a:auto", admin_tid)
    if data == "a:automsg":
        set_state(conn, admin_tid, "set_auto", {})
        return tg.edit(chat_id, mid, "Send the auto broadcast text. It goes to active users on the timer.", kb_cancel("a:auto"))
    if data == "a:automin":
        set_state(conn, admin_tid, "set_automin", {})
        return tg.edit(chat_id, mid, "Send minutes between sends. Minimum 30, maximum 1440.", kb_cancel("a:auto"))
    if data == "a:btns":
        text, markup = buttons_board(conn)
        return tg.edit(chat_id, mid, text, markup)
    if data.startswith("a:btog:"):
        idx = data.split(":")[-1]
        rows = load_menu(conn)
        if idx.isdigit() and 0 <= int(idx) < len(rows):
            rows[int(idx)]["enabled"] = not rows[int(idx)].get("enabled", True)
            save_menu(conn, rows)
        text, markup = buttons_board(conn)
        return tg.edit(chat_id, mid, text, markup)
    if data.startswith("a:bcol:"):
        idx = data.split(":")[-1]
        rows = load_menu(conn)
        order = [key for key, _name in _BTN_COLORS]
        if idx.isdigit() and 0 <= int(idx) < len(rows):
            curr = rows[int(idx)].get("style") or ""
            if curr not in order:
                curr = "primary"
            rows[int(idx)]["style"] = order[(order.index(curr) + 1) % len(order)]
            save_menu(conn, rows)
        text, markup = buttons_board(conn)
        return tg.edit(chat_id, mid, text, markup)
    if data.startswith("a:bren:"):
        idx = data.split(":")[-1]
        rows = load_menu(conn)
        if not idx.isdigit() or not 0 <= int(idx) < len(rows):
            text, markup = buttons_board(conn)
            return tg.edit(chat_id, mid, text, markup)
        set_state(conn, admin_tid, "btn_name", {"i": int(idx)})
        cur = rows[int(idx)]
        return tg.edit(
            chat_id,
            mid,
            f"Rename button\nCurrent: <b>{esc(cur['label'])}</b>\n\nSend the new name.",
            kb_cancel("a:btns"),
        )
    if data.startswith("a:bemo:"):
        idx = data.split(":")[-1]
        rows = load_menu(conn)
        if not idx.isdigit() or not 0 <= int(idx) < len(rows):
            text, markup = buttons_board(conn)
            return tg.edit(chat_id, mid, text, markup)
        set_state(conn, admin_tid, "btn_emoji", {"i": int(idx)})
        cur = rows[int(idx)]
        return tg.edit(
            chat_id,
            mid,
            f"Button sticker\n<b>{esc(cur['label'])}</b>\n\nSend one premium sticker.",
            kb_cancel("a:btns"),
        )
    if data == "a:badd":
        return tg.edit(chat_id, mid, "What should the new button open?", inline([
            [btn("Get Number", "a:bgo:u:apps", "primary", "phone"), btn("Live Traffic", "a:bgo:u:live", "success", "pulse")],
            [btn("My Account", "a:bgo:u:acct", "primary", "top"), btn("Statistics", "a:bgo:u:stats", "primary", "traffic")],
            [btn("Leaderboard", "a:bgo:u:top", "primary", "crown"), btn("Support", "a:bgo:u:sup", "primary", "support")],
            [btn("« Buttons", "a:btns", "danger", "cross")],
        ]))
    if data.startswith("a:bgo:"):
        go = data.split(":", 2)[-1]
        if go not in ACTIONS:
            return tg.edit(chat_id, mid, admin_home_text(conn), kb_admin(conn))
        set_state(conn, admin_tid, "set_btn", {"i": -1, "go": go})
        return tg.edit(chat_id, mid, "Send the button name. Then send one premium sticker in the next message.", kb_cancel("a:btns"))
    if data.startswith("a:bdel:"):
        idx = data.split(":")[-1]
        rows = load_menu(conn)
        if idx.isdigit() and 0 <= int(idx) < len(rows) and len(rows) > 1:
            rows.pop(int(idx))
            save_menu(conn, rows)
        return admin_nav(conn, tg, chat_id, mid, "a:btns", admin_tid)
    if data.startswith("a:bed:"):
        idx = data.split(":")[-1]
        rows = load_menu(conn)
        if not idx.isdigit() or int(idx) >= len(rows):
            return tg.edit(chat_id, mid, admin_home_text(conn), kb_admin(conn))
        set_state(conn, admin_tid, "set_btn", {"i": int(idx), "go": rows[int(idx)]["go"]})
        cur = rows[int(idx)]
        return tg.edit(
            chat_id,
            mid,
            f"Button: <b>{esc(cur['label'])}</b>\n\nSend a new name, then send a premium sticker as its own message. You can send either one.",
            inline([[btn("Remove", f"a:bdel:{idx}", "danger", "cross")], [btn("« Buttons", "a:btns", "danger", "cross")]]),
        )
    if data == "a:panels":
        return tg.edit(chat_id, mid, panels_text(conn), panels_kb(conn))
    if data == "a:papi":
        set_state(conn, admin_tid, "panel_api_name", {})
        return tg.edit(chat_id, mid, "🔑 <b>Add API Token</b>\n\nSend the panel name.", kb_cancel("a:panels"))
    if data == "a:pup":
        set_state(conn, admin_tid, "panel_up_name", {})
        return tg.edit(chat_id, mid, "🔗 <b>Connect User + Password</b>\n\nSend the panel name.", kb_cancel("a:panels"))
    if data == "a:psync":
        with _PANEL_LOCK:
            _API_NEXT.clear()
            _PANEL_FAIL.clear()
            _SOTY["cool"] = 0
            _INTS.clear()
        for row in conn.execute("SELECT * FROM panels WHERE is_enabled=1 AND kind='api_token'").fetchall():
            _test_api_panel(conn, row)
        conn.execute("UPDATE panels SET last_sync_at=?, last_status=CASE WHEN kind='api_token' AND last_status!='saved' THEN last_status ELSE 'queued' END", (now(),))
        return tg.edit(chat_id, mid, panels_text(conn) + "\n\n🔄 Sync completed.", panels_kb(conn))
    if data.startswith("a:ptog:"):
        pid = int(data.split(":")[-1])
        p = one(conn, "SELECT * FROM panels WHERE id=?", (pid,))
        if p:
            conn.execute("UPDATE panels SET is_enabled=? WHERE id=?", (0 if p["is_enabled"] else 1, pid))
        return tg.edit(chat_id, mid, panels_text(conn), panels_kb(conn))
    if data.startswith("a:pdel:"):
        conn.execute("DELETE FROM panels WHERE id=?", (int(data.split(":")[-1]),))
        return tg.edit(chat_id, mid, panels_text(conn), panels_kb(conn))
    if data.startswith("a:ptest:"):
        pid = int(data.split(":")[-1])
        p = one(conn, "SELECT * FROM panels WHERE id=?", (pid,))
        if not p:
            return tg.edit(chat_id, mid, "Panel not found.", panels_kb(conn))
        if p["kind"] == "api_token":
            ok, msg = _test_api_panel(conn, p)
            p = one(conn, "SELECT * FROM panels WHERE id=?", (pid,))
            note = f"✅ <b>Connected:</b> {esc(msg)}" if ok else f"⚠️ <b>Failed:</b> {esc(msg)}"
        else:
            note = "ℹ️ Live test runs automatically during polling for User + Password panels."
        ptype = "iVASMS / Bearer API v1" if (p["kind"] == "api_token" and _is_v1_bearer_panel(p["base_url"], p["secret"])) else ("API token" if p["kind"] == "api_token" else "User + password")
        text = (
            f"📦 <b>{esc(p['name'])}</b>\n\nType: <b>{ptype}</b>\n"
            f"URL: {esc(p['base_url'] or '—')}\nSecret: <code>••••{esc(p['secret'][-4:])}</code>\n"
            f"Status: <b>{'Enabled' if p['is_enabled'] else 'Disabled'}</b> · {esc(p['last_status'] or 'saved')}\n\n{note}"
        )
        rows = [[btn("Test Connection", f"a:ptest:{p['id']}", "primary", "sync")]] if p["kind"] == "api_token" else []
        rows += [[btn("Disable" if p["is_enabled"] else "Enable", f"a:ptog:{p['id']}", "danger" if p["is_enabled"] else "success", "lock")], [btn("Remove", f"a:pdel:{p['id']}", "danger", "cross")], [btn("« Panels", "a:panels", "primary", "link")]]
        return tg.edit(chat_id, mid, text, inline(rows))
    if data.startswith("a:p:"):
        p = one(conn, "SELECT * FROM panels WHERE id=?", (int(data.split(":")[-1]),))
        if not p:
            return tg.edit(chat_id, mid, "Panel not found.", panels_kb(conn))
        ptype = "iVASMS / Bearer API v1" if (p["kind"] == "api_token" and _is_v1_bearer_panel(p["base_url"], p["secret"])) else ("API token" if p["kind"] == "api_token" else "User + password")
        text = (
            f"📦 <b>{esc(p['name'])}</b>\n\nType: <b>{ptype}</b>\n"
            f"URL: {esc(p['base_url'] or '—')}\nSecret: <code>••••{esc(p['secret'][-4:])}</code>\n"
            f"Status: <b>{'Enabled' if p['is_enabled'] else 'Disabled'}</b> · {esc(p['last_status'] or 'saved')}"
        )
        rows = [[btn("Test Connection", f"a:ptest:{p['id']}", "primary", "sync")]] if p["kind"] == "api_token" else []
        rows += [[btn("Disable" if p["is_enabled"] else "Enable", f"a:ptog:{p['id']}", "danger" if p["is_enabled"] else "success", "lock")], [btn("Remove", f"a:pdel:{p['id']}", "danger", "cross")], [btn("« Panels", "a:panels", "primary", "link")]]
        return tg.edit(chat_id, mid, text, inline(rows))
    if data == "a:live":
        text, markup = live_view(conn)
        return tg.edit(chat_id, mid, text, markup)
    if data == "a:otplogs" or data.startswith("a:otplogsp:"):
        page = int(data.split(":")[-1]) if data.startswith("a:otplogsp:") and data.split(":")[-1].isdigit() else 0
        text, markup = admin_otp_logs_view(conn, page)
        return tg.edit(chat_id, mid, text, markup)
    if data == "a:xotplogs":
        fname, xblob, count = otp_logs_export_xlsx(conn)
        sent = tg.send_file(chat_id, fname, xblob, f"User OTP Logs ({count})", XLSX)
        if not sent.get("ok"):
            text, markup = admin_otp_logs_view(conn, 0, notice="Could not send Excel file.", notice_ok=False)
            return tg.edit(chat_id, mid, text, markup)
        text, markup = admin_otp_logs_view(conn, 0, notice="User OTP Logs Excel sent to your DM.", notice_ok=True)
        return tg.edit(chat_id, mid, text, markup)
    if data == "a:wd":
        clear_state(conn, admin_tid)
        text, markup = admin_withdraw_db_view(conn)
        return tg.edit(chat_id, mid, text, markup)
    if data == "a:wdq":
        return tg.edit(chat_id, mid, wd_text(conn), wd_kb(conn))
    if data == "a:wdtog":
        set_setting(conn, "wd_on", "0" if setting(conn, "wd_on", "1") == "1" else "1")
        text, markup = admin_withdraw_db_view(conn)
        return tg.edit(chat_id, mid, text, markup)
    if data == "a:wdchat":
        set_state(conn, admin_tid, "set_wd_chat", {})
        return tg.edit(
            chat_id,
            mid,
            f"{emo('cash')}  <b>Set Withdraw Group</b>\n"
            "┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
            "1. Add this bot as <b>Admin</b> in your Withdraw Group.\n"
            "2. Send the numeric Chat ID (e.g. <code>-1001234567890</code>), <code>@group_username</code>, link, or forward any message from that group.\n\n"
            "Send <b>-</b> to clear.",
            kb_cancel("a:wd"),
        )
    if data == "a:wdname":
        set_state(conn, admin_tid, "set_wd_name", {})
        cur_name = setting(conn, "wd_chat_title", "").strip() or "Not set"
        return tg.edit(
            chat_id,
            mid,
            f"{emo('pen')}  <b>Set Withdraw Group Name</b>\n"
            "┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
            f"Current: <b>{esc(cur_name)}</b>\n\n"
            "Send the Withdraw Group Name (or send <b>-</b> to clear).",
            kb_cancel("a:wd"),
        )
    if data == "a:wdclr":
        set_setting(conn, "wd_chat", "")
        set_setting(conn, "wd_chat_title", "")
        text, markup = admin_withdraw_db_view(conn, notice="Withdraw group cleared.", notice_ok=True)
        return tg.edit(chat_id, mid, text, markup)
    if data.startswith("a:wd:"):
        _, _, pid, action = data.split(":")
        mapping = {"ok": "processing", "pay": "paid", "no": "rejected"}
        if action not in mapping:
            return tg.edit(chat_id, mid, wd_text(conn), wd_kb(conn))
        new_status = mapping[action]
        try:
            set_payout_status(conn, int(pid), new_status, reference=f"tg-{pid}" if action == "pay" else "")
        except ValueError as exc:
            return tg.edit(chat_id, mid, esc(str(exc)), wd_kb(conn))
        if new_status in {"paid", "rejected"}:
            try:
                p = one(conn, "SELECT p.*, u.telegram_id, u.username, u.first_name FROM payouts p JOIN users u ON u.id=p.user_id WHERE p.id=?", (int(pid),))
                msg_text = payout_notice_text(p, new_status) if p else ""
                if p and msg_text:
                    tg.send(p["telegram_id"], msg_text)
                if p:
                    _sync_wd_group_card(conn, tg, p, new_status, "Admin", admin_tid)
            except Exception:
                pass
        return tg.edit(chat_id, mid, wd_text(conn), wd_kb(conn))
    if data == "a:wdon":
        set_setting(conn, "wd_on", "0" if setting(conn, "wd_on", "1") == "1" else "1")
        return tg.edit(chat_id, mid, admin_home_text(conn), kb_admin(conn))
    if data == "a:refon":
        set_setting(conn, "ref_on", "0" if setting(conn, "ref_on", "1") == "1" else "1")
        return tg.edit(chat_id, mid, admin_home_text(conn), kb_admin(conn))
    if data == "a:reftog":
        set_setting(conn, "ref_on", "0" if setting(conn, "ref_on", "1") == "1" else "1")
        text, markup = admin_referral_view(conn)
        return tg.edit(chat_id, mid, text, markup)
    if data == "a:refpct":
        set_state(conn, admin_tid, "set_ref_pct", {})
        return tg.edit(
            chat_id,
            mid,
            f"{emo('cash')}  <b>Referral Commission (%)</b>\n┈┈┈┈┈┈┈┈┈┈┈┈┈\nCurrent: <b>{_ref_pct_str(conn)}%</b>\n\nSend the new commission percentage (0 to 100).\nExample: <b>10</b> or <b>5.5</b>",
            kb_cancel("a:home"),
        )
    if data == "a:otpdl":
        set_setting(conn, "otp_dl", "0" if setting(conn, "otp_dl", "0") == "1" else "1")
        return tg.edit(chat_id, mid, admin_home_text(conn), kb_admin(conn))
    if data == "a:otpstyle":
        text, markup = admin_otp_style_view(conn)
        return tg.edit(chat_id, mid, text, markup)
    if data.startswith("a:otps:"):
        picked = data.split(":")[-1]
        if picked in _OTP_STYLES:
            set_setting(conn, "otp_style", picked)
        text, markup = admin_otp_style_view(conn)
        return tg.edit(chat_id, mid, text, markup)
    if data == "a:otps_prev":
        sample_card, sample_kb = otp_face(
            conn,
            "491712348940",
            "TikTok",
            "Germany",
            "1008",
            True,
            body="1008 is your verification code.",
        )
        if isinstance(sample_card, dict) and sample_card.get("rich_html"):
            tg.send_rich(chat_id, sample_card["rich_html"], sample_kb, sample_card.get("fallback_html"))
        else:
            tg.send(chat_id, sample_card, sample_kb)
        return
    if data == "a:upstyle":
        text, markup = admin_upload_style_view(conn)
        return tg.edit(chat_id, mid, text, markup)
    if data.startswith("a:ups:"):
        picked = data.split(":")[-1]
        if picked in _UPLOAD_STYLES:
            set_setting(conn, "upload_style", picked)
        text, markup = admin_upload_style_view(conn)
        return tg.edit(chat_id, mid, text, markup)
    if data == "a:ups_prev":
        sample_country = {
            "id": 0,
            "application_id": 0,
            "app_name": "WhatsApp",
            "name": "Egypt",
            "dial": "20",
            "prefix": "",
            "icon": "🇪🇬",
        }
        rich_html, sample_kb, fallback_text = upload_channel_card(conn, sample_country, 500, seen=500, dup=0, skipped=0)
        if rich_html:
            tg.send_rich(chat_id, rich_html, sample_kb, fallback_text)
        else:
            tg.send(chat_id, fallback_text, sample_kb)
        return
    if data == "a:bak":
        text, markup = admin_backup_view(conn)
        return tg.edit(chat_id, mid, text, markup)
    if data == "a:baktog":
        cur_on = setting(conn, "backup_on", "1") == "1"
        set_setting(conn, "backup_on", "0" if cur_on else "1")
        text, markup = admin_backup_view(conn)
        return tg.edit(chat_id, mid, text, markup)
    if data == "a:bakchat":
        set_state(conn, admin_tid, "set_backup_chat", {})
        return tg.edit(
            chat_id,
            mid,
            f"{emo('sync')}  <b>Set Auto Backup Group</b>\n"
            "┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
            "1. Add this bot as <b>Admin</b> in your backup group or channel.\n"
            "2. Send the numeric Chat ID (e.g. <code>-1001234567890</code>), <code>@channel_username</code>, or forward any message from that channel.\n\n"
            "Send <b>-</b> to clear.",
            kb_cancel("a:bak"),
        )
    if data == "a:bakclr":
        set_setting(conn, "backup_chat", "")
        text, markup = admin_backup_view(conn)
        return tg.edit(chat_id, mid, text, markup)
    if data.startswith("a:baki:"):
        raw_h = data.split(":")[-1]
        if raw_h in {"1", "3", "6", "12", "24"}:
            set_setting(conn, "backup_every_h", raw_h)
            set_setting(conn, "backup_last", "0")
        text, markup = admin_backup_view(conn)
        return tg.edit(chat_id, mid, text, markup)
    if data.startswith("a:bakfmt:"):
        fmt = data.split(":")[-1]
        if fmt in {"xlsx", "both", "db"}:
            set_setting(conn, "backup_fmt", fmt)
        text, markup = admin_backup_view(conn)
        return tg.edit(chat_id, mid, text, markup)
    if data == "a:baknow":
        ok, note = run_backup_now(conn, tg)
        text, markup = admin_backup_view(conn, notice=note, notice_ok=ok)
        return tg.edit(chat_id, mid, text, markup)
    if data == "a:bakdl":
        try:
            blob = conn.serialize()
        except Exception:
            blob = b""
        if not blob:
            text, markup = admin_backup_view(conn, notice="Could not export database.", notice_ok=False)
            return tg.edit(chat_id, mid, text, markup)
        stamp = datetime.now(BD).strftime("%Y%m%d-%H%M")
        sent = tg.send_file(chat_id, f"SMS-ZONE-{stamp}.db", blob, "SMS ZONE database backup", "application/octet-stream")
        if not sent.get("ok"):
            text, markup = admin_backup_view(conn, notice="Could not send backup file.", notice_ok=False)
            return tg.edit(chat_id, mid, text, markup)
        text, markup = admin_backup_view(conn, notice="Backup .db sent to your DM.", notice_ok=True)
        return tg.edit(chat_id, mid, text, markup)
    if data == "a:xusers":
        fname, blob, count = users_export_xlsx(conn)
        sent = tg.send_file(chat_id, fname, blob, f"All users and balances ({count})", XLSX)
        if not sent.get("ok"):
            return tg.edit(chat_id, mid, "Could not send the Excel file.", users_kb(conn, 0))
        return tg.edit(chat_id, mid, users_text(conn, 0), users_kb(conn, 0))
    if data == "a:xuserscsv":
        fname, blob, count = users_export_csv(conn)
        sent = tg.send_file(chat_id, fname, blob, f"All users CSV ({count})", "text/csv")
        if not sent.get("ok"):
            return tg.edit(chat_id, mid, "Could not send the CSV file.", users_kb(conn, 0))
        return tg.edit(chat_id, mid, users_text(conn, 0), users_kb(conn, 0))
    if data == "a:xuserstxt":
        fname, blob, count = users_export_txt(conn)
        sent = tg.send_file(chat_id, fname, blob, f"All users TXT ({count})", "text/plain")
        if not sent.get("ok"):
            return tg.edit(chat_id, mid, "Could not send the TXT file.", users_kb(conn, 0))
        return tg.edit(chat_id, mid, users_text(conn, 0), users_kb(conn, 0))
    if data == "a:urestore":
        clear_state(conn, admin_tid)
        text, markup = admin_user_restore_view(conn)
        return tg.edit(chat_id, mid, text, markup)
    if data == "a:urestore_up":
        set_state(conn, admin_tid, "user_restore", {})
        return tg.edit(
            chat_id,
            mid,
            f"{emo('sync')}  <b>RESTORE USERS</b>\n"
            "┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
            "Send your user list file in any of these formats:\n"
            "• <b>Excel Sheet (.xlsx)</b>\n"
            "• <b>CSV (.csv)</b>\n"
            "• <b>Text File (.txt)</b>\n\n"
            "<i>You can send a file exported from this bot or your own file containing Telegram IDs, Names, Usernames, Balances, SMS, or Status. Or paste the lines directly.</i>",
            kb_cancel("a:urestore"),
        )
    if data == "a:rec":
        clear_state(conn, admin_tid)
        text, markup = admin_recovery_view(conn)
        return tg.edit(chat_id, mid, text, markup)
    if data == "a:rectog":
        cur_on = setting(conn, "rec_on", "1") == "1"
        set_setting(conn, "rec_on", "0" if cur_on else "1")
        text, markup = admin_recovery_view(conn)
        return tg.edit(chat_id, mid, text, markup)
    if data == "a:recchat":
        set_state(conn, admin_tid, "set_rec_chat", {})
        return tg.edit(
            chat_id,
            mid,
            f"{emo('gear')}  <b>Set Recovery Group</b>\n"
            "┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
            "1. Add this bot as <b>Admin</b> in your Bot Recovery Group.\n"
            "2. Send the numeric Chat ID (e.g. <code>-1001234567890</code>), <code>@group_username</code>, link, or forward any message from that group.\n\n"
            "Send <b>-</b> to clear.",
            kb_cancel("a:rec"),
        )
    if data == "a:recname":
        set_state(conn, admin_tid, "set_rec_name", {})
        cur_name = setting(conn, "rec_chat_title", "").strip() or "Not set"
        return tg.edit(
            chat_id,
            mid,
            f"{emo('pen')}  <b>Set Recovery Group Name</b>\n"
            "┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
            f"Current: <b>{esc(cur_name)}</b>\n\n"
            "Send the Recovery Group Name (or send <b>-</b> to clear).",
            kb_cancel("a:rec"),
        )
    if data == "a:recclr":
        set_setting(conn, "rec_chat", "")
        set_setting(conn, "rec_chat_title", "")
        text, markup = admin_recovery_view(conn, notice="Recovery group cleared.", notice_ok=True)
        return tg.edit(chat_id, mid, text, markup)
    if data.startswith("a:reci:"):
        raw_h = data.split(":")[-1]
        if raw_h in {"1", "3", "6", "12", "24"}:
            set_setting(conn, "rec_every_h", raw_h)
            set_setting(conn, "rec_last", "0")
        text, markup = admin_recovery_view(conn)
        return tg.edit(chat_id, mid, text, markup)
    if data == "a:recnow":
        ok, note = run_recovery_now(conn, tg)
        text, markup = admin_recovery_view(conn, notice=note, notice_ok=ok)
        return tg.edit(chat_id, mid, text, markup)
    if data == "a:recdl":
        fname, rblob, summary = build_recovery_file_bytes(conn)
        caption = (
            f"🛠 SMS ZONE Recovery · Panels: {summary['panels']} · "
            f"Buttons: {summary['menu']} · Services: {summary['apps']} · Countries: {summary['countries']}"
        )
        sent = tg.send_file(chat_id, fname, rblob, caption, "application/json")
        if not sent.get("ok"):
            text, markup = admin_recovery_view(conn, notice="Could not send recovery file.", notice_ok=False)
            return tg.edit(chat_id, mid, text, markup)
        text, markup = admin_recovery_view(conn, notice="Recovery file sent to your DM.", notice_ok=True)
        return tg.edit(chat_id, mid, text, markup)
    if data == "a:recrest":
        set_state(conn, admin_tid, "rec_restore", {})
        return tg.edit(
            chat_id,
            mid,
            f"{emo('sync')}  <b>RESTORE BOT CONFIGURATION</b>\n"
            "┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
            "Send your <b>.json Recovery File</b> exported from Bot Recovery Mood.\n\n"
            "This will instantly restore:\n"
            "• All connected <b>Panels</b>\n"
            "• All <b>Menu Buttons &amp; Custom Emojis</b>\n"
            "• All <b>Services, Countries, Flags &amp; Rates</b>\n"
            "• All <b>Bot Settings, Channels, Groups &amp; Admins</b>",
            kb_cancel("a:rec"),
        )
    if data == "a:xwd":
        rows = conn.execute(
            """
            SELECT p.public_id, u.telegram_id, u.username, p.amount_micro, p.method, p.address, p.status, p.requested_at
            FROM payouts p JOIN users u ON u.id=p.user_id
            ORDER BY p.id DESC
            """
        ).fetchall()
        sheet = [["Payout", "Telegram ID", "Username", "Amount", "Method", "Address", "Status", "Requested"]]
        sheet.extend(
            [r["public_id"], r["telegram_id"], r["username"] or "", format_usd(r["amount_micro"]), r["method"], r["address"], r["status"], r["requested_at"]]
            for r in rows
        )
        sent = tg.send_file(chat_id, "SMS-ZONE-payouts.xlsx", xlsx_bytes([("Payouts", sheet)]), "Payouts", XLSX)
        if not sent.get("ok"):
            text, markup = admin_withdraw_db_view(conn, notice="Could not send Excel file.", notice_ok=False)
            return tg.edit(chat_id, mid, text, markup)
        text, markup = admin_withdraw_db_view(conn, notice="Withdraw Excel sent to your DM.", notice_ok=True)
        return tg.edit(chat_id, mid, text, markup)
    if data == "a:xnum":
        rows = conn.execute(
            """
            SELECT a.name app_name, c.name country_name, n.phone, n.is_active, n.held
            FROM numbers n
            JOIN applications a ON a.id=n.application_id
            LEFT JOIN countries c ON c.id=n.country_id
            ORDER BY a.name, c.name, n.id
            """
        ).fetchall()
        sheet = [["Application", "Country", "Phone", "Active", "Held"]]
        sheet.extend([r["app_name"], r["country_name"] or "", r["phone"], r["is_active"], r["held"]] for r in rows)
        sent = tg.send_file(chat_id, "SMS-ZONE-numbers.xlsx", xlsx_bytes([("Numbers", sheet)]), "Number stock", XLSX)
        if not sent.get("ok"):
            return tg.edit(chat_id, mid, "Could not send the Excel file.", inline([[btn("← Numbers", "a:numbers", "primary", "sim")]]))
        text, markup = numbers_board(conn)
        return tg.edit(chat_id, mid, text, markup)
    if data == "a:xlive":
        rows = conn.execute(
            """
            SELECT service, country, COUNT(*) n
            FROM otp_flow
            WHERE created_at>=?
            GROUP BY service, country
            ORDER BY n DESC
            """,
            (live_cut(),),
        ).fetchall()
        sheet = [["Service", "Country", "OTPs"]]
        folded = {}
        for r in rows:
            name = _canon_service(r["service"])
            country = r["country"] or "Unknown"
            folded[(name, country)] = folded.get((name, country), 0) + int(r["n"] or 0)
        sheet.extend([name, country, count] for (name, country), count in sorted(folded.items(), key=lambda item: item[1], reverse=True))
        sent = tg.send_file(chat_id, "SMS-ZONE-live.xlsx", xlsx_bytes([("Live", sheet)]), "Last 15 minutes", XLSX)
        if not sent.get("ok"):
            return tg.edit(chat_id, mid, "Could not send the Excel file.", inline([[btn("← Live", "a:live", "primary", "pulse")]]))
        text, markup = live_view(conn)
        return tg.edit(chat_id, mid, text, markup)
    if data == "a:bal":
        set_state(conn, admin_tid, "bal_target", {})
        return tg.edit(
            chat_id,
            mid,
            f"{emo('cash')}  <b>Adjust Balance</b>\n┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
            "Send the user's <b>Telegram UID</b> or <b>@username</b>.\n"
            "Example: <code>9168432787</code> or <code>@username</code>",
            kb_cancel("a:home"),
        )
    if data.startswith("a:balu:"):
        parts = data.split(":")
        if len(parts) < 4 or not parts[2].isdigit() or parts[3] not in {"add", "sub"}:
            return tg.edit(chat_id, mid, admin_home_text(conn), kb_admin(conn))
        target = one(conn, "SELECT * FROM users WHERE id=?", (int(parts[2]),))
        if not target:
            return tg.edit(chat_id, mid, "User not found.", kb_back_admin())
        op = parts[3]
        bal = balance(conn, target["id"])
        set_state(conn, admin_tid, "bal_amount", {"uid": target["id"], "op": op})
        title = "Add Balance" if op == "add" else "Deduct Balance"
        verb = "add" if op == "add" else "deduct"
        return tg.edit(
            chat_id,
            mid,
            f"{emo('plus' if op == 'add' else 'cross')}  <b>{title}</b>\n"
            "┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
            f"User: <code>{esc(target['telegram_id'])}</code>\n"
            f"Current: <b>{format_usd(bal)}</b>\n\n"
            f"Send the amount (USD/USDT) to {verb}.\nExample: <b>5</b> or <b>0.50</b>",
            kb_cancel("a:home"),
        )
    if data == "a:uview":
        set_state(conn, admin_tid, "uview_target", {})
        return tg.edit(
            chat_id,
            mid,
            f"{emo('id')}  <b>User View (A–Z Details)</b>\n"
            "┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
            "Send the user's <b>UID / Telegram User ID</b>, <b>Internal ID</b> (e.g. <code>#12</code>), or <b>@username</b>.\n\n"
            "Example: <code>9168432787</code> or <code>@username</code>",
            kb_cancel("a:home"),
        )
    if data == "a:users" or data.startswith("a:up:"):
        page = int(data.split(":")[-1]) if data.startswith("a:up:") else 0
        return tg.edit(chat_id, mid, users_text(conn, page), users_kb(conn, page))
    if data.startswith("a:u:"):
        uid_s = data.split(":")[-1]
        t = one(conn, "SELECT * FROM users WHERE id=?", (int(uid_s),)) if uid_s.isdigit() else None
        if not t:
            return tg.edit(chat_id, mid, "User not found.", kb_back_admin())
        text, markup = admin_user_az_card(conn, t)
        return tg.edit(chat_id, mid, text, markup)
    if data.startswith("a:uotp:"):
        parts = data.split(":")
        if len(parts) < 3 or not parts[2].isdigit():
            return tg.edit(chat_id, mid, admin_home_text(conn), kb_admin(conn))
        t = one(conn, "SELECT * FROM users WHERE id=?", (int(parts[2]),))
        if not t:
            return tg.edit(chat_id, mid, "User not found.", kb_back_admin())
        page = int(parts[3]) if len(parts) > 3 and parts[3].isdigit() else 0
        text, markup = admin_user_otp_history_view(conn, t, page)
        return tg.edit(chat_id, mid, text, markup)
    if data.startswith("a:utxn:"):
        parts = data.split(":")
        if len(parts) < 3 or not parts[2].isdigit():
            return tg.edit(chat_id, mid, admin_home_text(conn), kb_admin(conn))
        t = one(conn, "SELECT * FROM users WHERE id=?", (int(parts[2]),))
        if not t:
            return tg.edit(chat_id, mid, "User not found.", kb_back_admin())
        page = int(parts[3]) if len(parts) > 3 and parts[3].isdigit() else 0
        text, markup = admin_user_txn_wd_view(conn, t, page)
        return tg.edit(chat_id, mid, text, markup)
    if data == "a:blk" or data.startswith("a:blkp:"):
        page = int(data.split(":")[-1]) if data.startswith("a:blkp:") and data.split(":")[-1].isdigit() else 0
        text, markup = block_board(conn, page)
        return tg.edit(chat_id, mid, text, markup)
    if data == "a:bid":
        set_state(conn, admin_tid, "blk_id", {})
        return tg.edit(chat_id, mid, "Send the Telegram ID to block.", kb_cancel("a:blk"))
    if data.startswith("a:ublk:"):
        parts = data.split(":")
        if len(parts) < 4 or not parts[2].isdigit() or parts[3] not in {"active", "blocked"}:
            return tg.edit(chat_id, mid, users_text(conn, 0), users_kb(conn, 0))
        target = one(conn, "SELECT telegram_id FROM users WHERE id=?", (int(parts[2]),))
        dest = parts[4] if len(parts) > 4 else "card"
        page = int(parts[5]) if len(parts) > 5 and parts[5].isdigit() else 0
        if target and is_admin(conn, target["telegram_id"]):
            return tg.edit(chat_id, mid, "That account stays active.", kb_admin(conn))
        conn.execute("UPDATE users SET status=? WHERE id=?", (parts[3], int(parts[2])))
        if parts[3] == "active":
            set_setting(conn, f"dry_from:{parts[2]}", now())
            set_setting(conn, f"dry:{parts[2]}", "0")
        if dest == "blk":
            text, markup = block_board(conn, page)
            return tg.edit(chat_id, mid, text, markup)
        if dest == "list":
            return tg.edit(chat_id, mid, users_text(conn, page), users_kb(conn, page))
        return admin_nav(conn, tg, chat_id, mid, f"a:u:{parts[2]}", admin_tid)
    if data == "a:admins":
        board, markup = admins_board(conn, admin_tid)
        return tg.edit(chat_id, mid, board, markup)
    if data == "a:adadd":
        if not is_owner(conn, admin_tid):
            return tg.edit(chat_id, mid, "Only the owner can add an admin.", kb_back_admin())
        set_state(conn, admin_tid, "add_admin", {})
        return tg.edit(chat_id, mid, "Send the new admin Telegram ID.", kb_cancel("a:admins"))
    if data.startswith("a:addel:"):
        if not is_owner(conn, admin_tid):
            return tg.edit(chat_id, mid, "Only the owner can remove an admin.", kb_back_admin())
        target = data.split(":", 2)[2]
        if target == str(_ADMIN_ID):
            board, markup = admins_board(conn, admin_tid)
            return tg.edit(chat_id, mid, "The owner stays.\n\n" + board, markup)
        conn.execute("DELETE FROM admins WHERE telegram_id=?", (target,))
        board, markup = admins_board(conn, admin_tid)
        return tg.edit(chat_id, mid, "Admin removed.\n\n" + board, markup)
    if data == "a:bc":
        set_state(conn, admin_tid, "broadcast", {})
        return tg.edit(chat_id, mid, "Send the message everyone should see.\nPhotos, text, and premium stickers stay exactly as you send them.\nType <b>cancel</b> to stop.", kb_cancel("a:home"))
    if data == "a:pbc":
        set_state(conn, admin_tid, "pbc_target", {})
        return tg.edit(
            chat_id,
            mid,
            f"{emo('mail')}  <b>Personal Broadcast</b>\n┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
            "Send the user's <b>Telegram UID</b> or <b>@username</b>.\n"
            "Example: <code>9168432787</code> or <code>@username</code>",
            kb_cancel("a:home"),
        )
    if data.startswith("a:pbcu:"):
        uid_part = data.split(":")[-1]
        if not uid_part.isdigit():
            return tg.edit(chat_id, mid, admin_home_text(conn), kb_admin(conn))
        target = one(conn, "SELECT * FROM users WHERE id=?", (int(uid_part),))
        if not target:
            return tg.edit(chat_id, mid, "User not found.", kb_back_admin())
        set_state(conn, admin_tid, "pbc_msg", {"uid": target["id"], "tid": str(target["telegram_id"])})
        un = f"@{esc(target['username'])}" if target["username"] else "—"
        return tg.edit(
            chat_id,
            mid,
            f"{emo('mail')}  <b>Personal Broadcast</b>\n┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
            f"Recipient: <b>{esc(target['first_name'] or target['telegram_id'])}</b> ({un})\n"
            f"UID: <code>{esc(target['telegram_id'])}</code>\n\n"
            "Send the message for this user.\n"
            "Text, photos, videos, files, and premium stickers stay as you send them.\n"
            "Type <b>cancel</b> to stop.",
            kb_cancel("a:pbcx"),
        )
    if data == "a:pbcx":
        clear_state(conn, admin_tid)
        return tg.edit(chat_id, mid, "Personal broadcast cancelled.", kb_admin(conn))
    if data == "a:pbcgo":
        pstate, ppayload = get_state(conn, admin_tid)
        if pstate != "pbc_ready":
            clear_state(conn, admin_tid)
            return tg.edit(chat_id, mid, "Personal broadcast session expired. Start again.", kb_admin(conn))
        target = one(conn, "SELECT * FROM users WHERE id=?", (int(ppayload.get("uid") or 0),))
        from_chat = str(ppayload.get("from_chat") or "").strip()
        src_mid = str(ppayload.get("mid") or "").strip()
        clear_state(conn, admin_tid)
        if not target or not re.fullmatch(r"-?\d+", from_chat) or not src_mid.isdigit():
            return tg.edit(chat_id, mid, "Could not send personal broadcast. Try again.", kb_admin(conn))
        res = tg.copy_to(target["telegram_id"], from_chat, int(src_mid))
        label = target["first_name"] or target["telegram_id"]
        un = f"@{esc(target['username'])}" if target["username"] else "—"
        if res.get("ok"):
            return tg.edit(
                chat_id,
                mid,
                f"{emo('ok')}  <b>Personal Broadcast Sent</b>\n┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
                f"Recipient: <b>{esc(label)}</b> ({un})\n"
                f"UID: <code>{esc(target['telegram_id'])}</code>",
                kb_admin(conn),
            )
        err = res.get("description") or "Could not deliver message (user may have blocked the bot)."
        return tg.edit(
            chat_id,
            mid,
            f"{emo('cross')}  <b>Failed to Send</b>\n┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
            f"UID: <code>{esc(target['telegram_id'])}</code>\n"
            f"Reason: {esc(err)}",
            kb_admin(conn),
        )
    if data == "a:bcx":
        set_setting(conn, "bc_from", "")
        set_setting(conn, "bc_mid", "")
        set_setting(conn, "bc_queue", "")
        set_setting(conn, "bc_body", "")
        set_setting(conn, "bc_ok", "0")
        set_setting(conn, "bc_fail", "0")
        set_setting(conn, "bc_total", "0")
        set_setting(conn, "bc_admin", "")
        return tg.edit(chat_id, mid, "Broadcast cancelled.", kb_admin(conn))
    if data == "a:bcgo":
        src = setting(conn, "bc_from", "").strip()
        mid_src = setting(conn, "bc_mid", "").strip()
        if not re.fullmatch(r"-?\d+", src) or not mid_src.isdigit():
            return tg.edit(chat_id, mid, "Send the broadcast message again.", kb_admin(conn))
        ids = [str(r["telegram_id"]) for r in conn.execute("SELECT telegram_id FROM users WHERE status='active'")]
        set_setting(conn, "bc_ok", "0")
        set_setting(conn, "bc_fail", "0")
        set_setting(conn, "bc_total", str(len(ids)))
        set_setting(conn, "bc_admin", str(chat_id))
        set_setting(conn, "bc_queue", json.dumps(ids))
        return tg.edit(chat_id, mid, f"🚀 Sending <b>10x Turbo Broadcast</b> to <b>{format_count(len(ids))}</b> users.\nPremium stickers stay as you sent them.", kb_admin(conn))
    if data.startswith("a:cd:"):
        delta = data.split(":")[-1]
        if delta not in {"0", "+5", "-5", "+0"}:
            return tg.edit(chat_id, mid, admin_home_text(conn), kb_admin(conn))
        cur = int(setting(conn, "timer_sec", "0") or 0)
        step = 0 if delta in {"0", "+0"} else int(delta)
        set_setting(conn, "timer_sec", str(max(0, min(3600, cur + step))))
        data = "a:set"
    if data == "a:preview":
        return tg.edit(chat_id, mid, f"{emo('mail')}  <b>Welcome Preview</b>\n┈┈┈┈┈┈┈┈┈┈┈┈┈\n{esc(setting(conn,'welcome'))}", inline([[btn("« Settings", "a:set", "danger", "gear")]]))
    if data == "a:dblk":
        set_setting(conn, "dry_on", "0" if setting(conn, "dry_on", "0") == "1" else "1")
        data = "a:set"
    if data == "a:dlim":
        set_state(conn, admin_tid, "set_dry", {})
        return tg.edit(chat_id, mid, "Send the auto-block limit.\nExample  <b>100</b>\n\nOff keeps the number saved and blocks nobody.", kb_cancel("a:set"))
    if data == "a:set":
        timer = int(setting(conn, "timer_sec", "0") or 0)
        dry_on, dry_limit = dry_rule(conn)
        timer_txt = "instant" if timer == 0 else f"{timer}s"
        minimum = format_usd(int(setting(conn, "min_payout_micro", "50000000")))
        dev_val = setting(conn, "developer", "").strip() or "Not set"
        ch_cnt = len(get_channels(conn))
        text = (
            f"{emo('gear')}  <b>Settings</b>\n┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
            f"{emo('cal')}  Timer  ·  <b>{timer_txt}</b>\n"
            f"{emo('cash')}  Min WD  ·  <b>{minimum}</b>\n"
            f"{emo('star')}  OTP Rate  ·  <b>Per Upload</b>\n"
            f"{emo('mega')}  Channels  ·  <b>{ch_cnt}</b>\n"
            f"{emo('lock')}  Auto-block  ·  <b>{'ON' if dry_on else 'OFF'}</b>  ·  limit  <b>{format_count(dry_limit)}</b>\n"
            f"{emo('link')}  Developer  ·  <code>{esc(dev_val)}</code>"
        )
        return tg.edit(chat_id, mid, text, inline([
            [btn(f"Timer  {timer_txt}", "a:cd:+0", "primary", "cal"), btn(f"Min WD  {minimum}", "a:smin", "primary", "cash")],
            [btn("+5s", "a:cd:+5", "primary", "ok"), btn("-5s", "a:cd:-5", "danger", "cross")],
            [btn("Instant", "a:cd:0", "success", "ok")],
            [btn("Auto-block ON" if dry_on else "Auto-block OFF", "a:dblk", "danger" if dry_on else "success", "lock"), btn(f"Limit  {format_count(dry_limit)}", "a:dlim", "primary", "pen")],
            [btn("Branding", "a:brand", "primary", "pen"), btn("Buttons", "a:btns", "primary", "plus")],
            [btn("Welcome Msg", "a:wel", "primary", "mail"), btn("Welcome Preview", "a:preview", "success", "mail")],
            [btn("Auto Cast", "a:auto", "primary", "mega"), btn("Support", "a:ssup", "primary", "support")],
            [btn("Connect Developer", "a:sdev", "success" if setting(conn, "developer", "").strip() else "primary", "link"), btn(f"Channels ({ch_cnt})", "a:chan", "primary", "mega")],
            [btn("OTP Group", "a:otpgrp", "primary", "phone"), btn("Traffic", "a:traf", "primary", "pulse")],
            [btn("Referral", "a:ref", "primary", "people")],
            [btn("← Back", "a:close", "danger", "cross")],
        ]))
    if data == "a:chan":
        text, markup = admin_channels_view(conn)
        return tg.edit(chat_id, mid, text, markup)
    if data == "a:chadd":
        set_state(conn, admin_tid, "add_channel", {})
        return tg.edit(
            chat_id,
            mid,
            f"{emo('mega')}  <b>Add Channel</b>\n"
            "┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
            "1. Make this bot <b>Admin</b> in your channel.\n"
            "2. Send the channel link (<code>https://t.me/...</code>), <code>@username</code>, numeric Chat ID (<code>-100...</code>), or forward any message from the channel.",
            kb_cancel("a:chan"),
        )
    if data.startswith("a:chdel:"):
        idx_s = data.split(":")[-1]
        chs = get_channels(conn)
        if idx_s.isdigit() and 0 <= int(idx_s) < len(chs):
            chs.pop(int(idx_s))
            save_channels(conn, chs)
        text, markup = admin_channels_view(conn, notice="Channel removed.")
        return tg.edit(chat_id, mid, text, markup)
    if data == "a:otpgrp":
        set_state(conn, admin_tid, "set_otp_group", {})
        return tg.edit(
            chat_id,
            mid,
            f"{emo('support')}  <b>Set OTP Group</b>\n"
            "┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
            "Send the OTP Group link (<code>https://t.me/...</code>), <code>@username</code>, numeric Chat ID (<code>-100...</code>), or forward any message from the group.\n\n"
            "Send <b>-</b> to clear.",
            kb_cancel("a:chan"),
        )
    if data == "a:smin":
        set_state(conn, admin_tid, "set_min", {})
        return tg.edit(chat_id, mid, "Send minimum payout, example <b>50</b>.", kb_cancel("a:set"))
    if data == "a:srate":
        set_state(conn, admin_tid, "set_rate", {})
        return tg.edit(chat_id, mid, "Send SMS rate, example <b>0.045</b>.", kb_cancel("a:set"))
    if data == "a:wel":
        set_state(conn, admin_tid, "set_welcome", {})
        return tg.edit(chat_id, mid, f"{emo('spark')}  Current:\n{esc(setting(conn,'welcome'))}\n\nSend the new welcome text.", kb_cancel("a:set"))
    if data == "a:ref":
        text, markup = admin_referral_view(conn)
        return tg.edit(chat_id, mid, text, markup)
    asks = {
        "a:brand": ("set_company", "Send the brand name."),
        "a:ssup": ("set_support", "Send the support contact, example @support."),
        "a:sdev": ("set_developer", "Send the Developer @username or https://t.me/... link (or - to clear)."),
        "a:traf": ("set_traffic_link", "Send the traffic link, or - to clear."),
        "a:refnote": ("set_referral", "Send the referral note, or - to clear."),
    }
    if data in asks:
        state, prompt = asks[data]
        set_state(conn, admin_tid, state, {})
        return tg.edit(chat_id, mid, prompt, kb_cancel("a:set"))
    return tg.edit(chat_id, mid, admin_home_text(conn), kb_admin(conn))


def _wd_bd_date_time(iso_stamp=None):
    if iso_stamp:
        try:
            dt = datetime.strptime(str(iso_stamp)[:19], "%Y-%m-%dT%H:%M:%S").replace(tzinfo=timezone.utc).astimezone(BD)
            return dt.strftime("%d %b %Y"), dt.strftime("%I:%M %p BD")
        except ValueError:
            pass
    dt = datetime.now(BD)
    return dt.strftime("%d %b %Y"), dt.strftime("%I:%M %p BD")


def _wd_group_kb(payout_id):
    return inline([
        [btn("Approve", f"wda:{payout_id}:pay", "success", "ok"), btn("Reject", f"wda:{payout_id}:no", "danger", "cross")]
    ])


def _wd_group_card_text(conn, payout, user, tk_rate=None, status_override=None, reviewer_name="", reviewer_tid=""):
    if tk_rate is None:
        try:
            tk_rate = float(setting(conn, "tk_rate", "125") or 125)
        except ValueError:
            tk_rate = 125.0
    st = status_override or payout["status"]
    wd_date, wd_time = _wd_bd_date_time(payout["requested_at"])
    uname = str(user["username"] or "").lstrip("@").strip()
    fname = str(user["first_name"] or "").strip() or str(user["telegram_id"])
    uname_line = f"@{esc(uname)}" if uname else esc(fname)
    if st == "paid":
        head = f"{emo('ok')}  <b>WITHDRAW APPROVED</b>"
    elif st == "rejected":
        head = f"{emo('cross')}  <b>WITHDRAW REJECTED</b>"
    else:
        head = f"{emo('cash')}  <b>NEW WITHDRAW REQUEST</b>"
    lines = [
        head,
        "┈┈┈┈┈┈┈┈┈┈┈┈┈",
        f"🧾 <b>Track ID:</b> <code>#{esc(payout['public_id'])}</code>",
        f"🆔 <b>User ID:</b> <code>{esc(user['telegram_id'])}</code>",
        f"👤 <b>User Name:</b> <b>{esc(fname)}</b> ({uname_line})",
        f"💰 <b>Withdraw Balance:</b> <b>{format_usd(payout['amount_micro'])}</b> ({_format_tk(payout['amount_micro'], tk_rate)} TK)",
        f"🏦 <b>Method:</b> <b>{esc(payout['method'])}</b>",
        f"📥 <b>Account:</b> <code>{esc(payout['address'])}</code>",
        f"📅 <b>Withdraw Date:</b> {esc(wd_date)}",
        f"🕒 <b>Withdraw Time:</b> {esc(wd_time)}",
        f"📌 <b>Status:</b> {STATUS.get(st, esc(st))}",
    ]
    if st in {"paid", "rejected"} and (reviewer_name or reviewer_tid):
        rev_dt, rev_tm = _wd_bd_date_time()
        who = esc(reviewer_name or reviewer_tid)
        lines.append(f"👮 <b>Reviewed By:</b> <b>{who}</b> (<code>{esc(reviewer_tid)}</code>) · {esc(rev_dt)} {esc(rev_tm)}")
    return "\n".join(lines)


def _sync_wd_group_card(conn, tg, payout, new_status, reviewer_name="", reviewer_tid=""):
    note = str(payout["admin_note"] or "").strip()
    if not note.startswith("wdmsg:"):
        return
    parts = note.split(":")
    if len(parts) != 3 or not parts[2].isdigit():
        return
    g_chat, g_mid = parts[1], int(parts[2])
    user_row = one(conn, "SELECT * FROM users WHERE id=?", (payout["user_id"],))
    if not user_row:
        return
    card_text = _wd_group_card_text(conn, payout, user_row, status_override=new_status, reviewer_name=reviewer_name, reviewer_tid=reviewer_tid)
    tg.edit(g_chat, g_mid, card_text, {"inline_keyboard": []})


def _handle_group_wd_cb(conn, q, tg, sender, chat_id, mid, data):
    if not is_admin(conn, sender.get("id")):
        return tg.answer(q.get("id"), "Admin only.")
    parts = data.split(":")
    if len(parts) != 3 or not parts[1].isdigit() or parts[2] not in {"pay", "no"}:
        return tg.answer(q.get("id"), "Invalid action.")
    pid = int(parts[1])
    action = parts[2]
    new_status = "paid" if action == "pay" else "rejected"
    p = one(conn, "SELECT p.*, u.telegram_id, u.username, u.first_name FROM payouts p JOIN users u ON u.id=p.user_id WHERE p.id=?", (pid,))
    if not p:
        return tg.answer(q.get("id"), "Withdraw request not found.")
    rev_name = str(sender.get("first_name") or sender.get("username") or sender.get("id") or "Admin")
    rev_tid = str(sender.get("id") or "")
    try:
        set_payout_status(conn, pid, new_status, reference=f"tg-{pid}" if action == "pay" else "")
    except ValueError:
        updated_text = _wd_group_card_text(conn, p, p, status_override=p["status"], reviewer_name=rev_name, reviewer_tid=rev_tid)
        tg.edit(chat_id, mid, updated_text, {"inline_keyboard": []})
        return tg.answer(q.get("id"), f"Already {p['status']}.")
    p_after = one(conn, "SELECT p.*, u.telegram_id, u.username, u.first_name FROM payouts p JOIN users u ON u.id=p.user_id WHERE p.id=?", (pid,)) or p
    msg_text = payout_notice_text(p_after, new_status)
    if msg_text:
        try:
            tg.send(p_after["telegram_id"], msg_text)
        except Exception:
            pass
    updated_text = _wd_group_card_text(conn, p_after, p_after, status_override=new_status, reviewer_name=rev_name, reviewer_tid=rev_tid)
    tg.edit(chat_id, mid, updated_text, {"inline_keyboard": []})
    answer_async(tg.token, q.get("id"), "Withdraw Approved!" if action == "pay" else "Withdraw Rejected!")


def admin_withdraw_db_view(conn, notice="", notice_ok=True):
    wd_on = setting(conn, "wd_on", "1") == "1"
    wd_chat = setting(conn, "wd_chat", "").strip()
    wd_title = setting(conn, "wd_chat_title", "").strip()
    has_chat = bool(re.fullmatch(r"-?\d{6,20}", wd_chat))
    counts = one(
        conn,
        """
        SELECT
          SUM(CASE WHEN status IN ('pending','processing') THEN 1 ELSE 0 END) pend_n,
          COALESCE(SUM(CASE WHEN status IN ('pending','processing') THEN amount_micro ELSE 0 END), 0) pend_usd,
          SUM(CASE WHEN status='paid' THEN 1 ELSE 0 END) paid_n,
          COALESCE(SUM(CASE WHEN status='paid' THEN amount_micro ELSE 0 END), 0) paid_usd,
          SUM(CASE WHEN status='rejected' THEN 1 ELSE 0 END) rej_n
        FROM payouts
        """,
    )
    pend_n = int(counts["pend_n"] or 0)
    pend_usd = int(counts["pend_usd"] or 0)
    paid_n = int(counts["paid_n"] or 0)
    paid_usd = int(counts["paid_usd"] or 0)
    rej_n = int(counts["rej_n"] or 0)
    grp_name_disp = esc(wd_title) if wd_title else "<i>Not set</i>"
    grp_id_disp = f"<code>{esc(wd_chat)}</code>" if has_chat else "<i>Not set</i>"
    lines = [
        f"{emo('cash')}  <b>WITHDRAW DETABASE</b>",
        "┈┈┈┈┈┈┈┈┈┈┈┈┈",
        f"• <b>Withdraw Status:</b> {'🟢 ON' if wd_on else '🔴 OFF'}",
        f"• <b>Group Name:</b> {grp_name_disp}",
        f"• <b>Group Chat ID:</b> {grp_id_disp}",
        f"• <b>Pending Queue:</b> <b>{format_count(pend_n)}</b> ({format_usd(pend_usd)})",
        f"• <b>Approved / Paid:</b> <b>{format_count(paid_n)}</b> ({format_usd(paid_usd)})",
        f"• <b>Rejected:</b> <b>{format_count(rej_n)}</b>",
        "",
        "<i>New withdraw requests are sent to your Withdraw Group with User ID, Username, Balance, Date, Time, and Approve / Reject buttons.</i>",
    ]
    if notice:
        icon = emo("ok") if notice_ok else emo("cross")
        lines.extend(["", f"{icon}  {esc(notice)}"])
    row_grp = [btn("Set Group Chat ID", "a:wdchat", "primary", "link"), btn("Set Group Name", "a:wdname", "primary", "pen")]
    rows = [
        [btn("Withdraw  ON" if wd_on else "Withdraw  OFF", "a:wdtog", "success" if wd_on else "danger", "ok" if wd_on else "cross")],
        row_grp,
    ]
    if has_chat or wd_title:
        rows.append([btn("Clear Withdraw Group", "a:wdclr", "danger", "cross")])
    rows.extend([
        [btn(f"Pending Queue ({pend_n})", "a:wdq", "danger" if pend_n else "primary", "cash"), btn("Withdraw Excel", "a:xwd", "success", "chart")],
        [btn("← Admin", "a:home", "danger", "cross")],
    ])
    return "\n".join(lines), inline(rows)


def wd_text(conn):
    rows = conn.execute(
        "SELECT p.*,u.telegram_id,u.username,u.first_name FROM payouts p JOIN users u ON u.id=p.user_id WHERE p.status IN ('pending','processing') ORDER BY p.id DESC LIMIT 15"
    ).fetchall()
    total = sum(r["amount_micro"] for r in rows)
    text = f"💸 <b>Withdraw Queue</b>\n────────────────\nPending · {len(rows)} · {format_usd(total)}\n"
    if not rows:
        text += "Nothing pending."
    else:
        for r in rows:
            tag = " · 🔵 Processing" if r["status"] == "processing" else ""
            wd_date, wd_time = _wd_bd_date_time(r["requested_at"])
            uname = f"@{r['username']}" if r["username"] else (r["first_name"] or r["telegram_id"])
            text += (
                f"\n#{esc(r['public_id'])} · {format_usd(r['amount_micro'])} · {esc(r['method'])}{tag}\n"
                f"{esc(uname)} (<code>{esc(r['telegram_id'])}</code>) · <code>{esc(r['address'])}</code>\n"
                f"📅 {esc(wd_date)} · 🕒 {esc(wd_time)}\n"
            )
    return text


def wd_kb(conn):
    rows = []
    for p in conn.execute("SELECT * FROM payouts WHERE status IN ('pending','processing') ORDER BY id DESC LIMIT 15"):
        row = []
        if p["status"] == "pending":
            row.append(btn(p["public_id"], f"a:wd:{p['id']}:ok", "primary", "ok"))
        row.extend([btn("Approve", f"a:wd:{p['id']}:pay", "success", "cash"), btn("Reject", f"a:wd:{p['id']}:no", "danger", "cross")])
        rows.append(row)
    rows.append([btn("Excel", "a:xwd", "success", "chart")])
    rows.append([btn("← Withdraw Detabase", "a:wd", "primary", "cash"), btn("← Admin", "a:home", "danger", "cross")])
    return inline(rows)


def users_page(conn, page):
    total = one(conn, "SELECT COUNT(*) n FROM users")["n"]
    rows = conn.execute(
        """
        SELECT u.*,
               (SELECT COALESCE(SUM(amount_micro),0) FROM transactions t WHERE t.user_id=u.id) bal
        FROM users u ORDER BY bal DESC, u.id DESC LIMIT 8 OFFSET ?
        """,
        (page * 8,),
    ).fetchall()
    return total, rows


def block_board(conn, page=0):
    total = int(one(conn, "SELECT COUNT(*) n FROM users WHERE status='blocked'")["n"])
    rows = conn.execute(
        """
        SELECT id, telegram_id, username, first_name
        FROM users WHERE status='blocked'
        ORDER BY id DESC LIMIT 8 OFFSET ?
        """,
        (max(0, int(page)) * 8,),
    ).fetchall()
    lines = [
        f"{emo('lock')}  <b>Block List</b>",
        "┈┈┈┈┈┈┈┈┈┈┈┈┈",
        f"Blocked  ·  <b>{format_count(total)}</b>",
        f"Auto-block  ·  <b>{'ON' if dry_rule(conn)[0] else 'OFF'}</b>  ·  limit  <b>{format_count(dry_rule(conn)[1])}</b>",
        "" if rows else "No blocked users.",
    ]
    buttons = []
    for row in rows:
        name = (row["username"] or row["first_name"] or row["telegram_id"])[:22]
        buttons.append([
            btn(name, f"a:u:{row['id']}", "danger", "lock"),
            btn("Unblock", f"a:ublk:{row['id']}:active:blk:{page}", "success", "ok"),
        ])
    nav = []
    if page > 0:
        nav.append(btn("←", f"a:blkp:{page - 1}", "primary", "cross"))
    if (page + 1) * 8 < total:
        nav.append(btn("→", f"a:blkp:{page + 1}", "primary", "ok"))
    if nav:
        buttons.append(nav)
    buttons.append([btn("Block by ID", "a:bid", "danger", "lock")])
    buttons.append([btn("← Back", "a:home", "danger", "cross")])
    return "\n".join(lines), inline(buttons)


def users_text(conn, page):
    total, rows = users_page(conn, page)
    blocked = int(one(conn, "SELECT COUNT(*) n FROM users WHERE status='blocked'")["n"])
    text = f"{emo('people')}  <b>Users</b>\n┈┈┈┈┈┈┈┈┈┈┈┈┈\nTotal  ·  <b>{format_count(total)}</b>  ·  blocked  <b>{format_count(blocked)}</b>\n"
    if not rows:
        text += "No users yet."
    else:
        for r in rows:
            name = r["username"] or r["first_name"] or r["telegram_id"]
            text += f"\n{esc(name)}  ·  <code>{esc(r['telegram_id'])}</code>\n{emo('cash')}  <b>{format_usd(r['bal'])}</b>"
    return text


def users_kb(conn, page):
    total, rows = users_page(conn, page)
    buttons = []
    for row in rows:
        name = (row["username"] or row["first_name"] or row["telegram_id"])[:18]
        label = f"{name}  {format_usd(row['bal'])}"
        if is_admin(conn, row["telegram_id"]):
            buttons.append([btn(label[:32], f"a:u:{row['id']}", "primary", "people")])
            continue
        nxt = "active" if row["status"] == "blocked" else "blocked"
        word = "Unblock" if row["status"] == "blocked" else "Block"
        buttons.append([
            btn(label[:24], f"a:u:{row['id']}", "danger" if row["status"] == "blocked" else "primary", "people"),
            btn(word, f"a:ublk:{row['id']}:{nxt}:list:{page}", "success" if nxt == "active" else "danger", "ok" if nxt == "active" else "lock"),
        ])
    nav = []
    if page > 0:
        nav.append(btn("←", f"a:up:{page-1}", "primary", "cross"))
    if (page + 1) * 8 < total:
        nav.append(btn("→", f"a:up:{page+1}", "primary", "ok"))
    if nav:
        buttons.append(nav)
    buttons.append([btn("Block List", "a:blk", "danger", "lock"), btn("Block by ID", "a:bid", "danger", "lock")])
    buttons.append([btn("Excel", "a:xusers", "success", "chart"), btn("CSV", "a:xuserscsv", "primary", "chart"), btn("TXT", "a:xuserstxt", "primary", "chart")])
    buttons.append([btn("Restore Users (Excel/CSV/TXT)", "a:urestore", "success", "sync")])
    buttons.append([btn("← Back", "a:close", "danger", "cross")])
    return inline(buttons)


def on_type(conn, tg, user, chat_id, text, state, payload, tid, entities=None, sticker_id="", msg_id=0):
    if text.startswith("/addadmin"):
        if not is_owner(conn, tid):
            clear_state(conn, tid)
            return tg.send(chat_id, home_screen(conn, user), kb_user(conn, user["telegram_id"]))
        parts = text.split(maxsplit=1)
        if len(parts) < 2 or not re.sub(r"\D", "", parts[1]):
            set_state(conn, tid, "add_admin", {})
            return tg.send(chat_id, "Send the new admin Telegram ID.", kb_cancel("a:admins"))
        try:
            new_id = add_extra_admin(conn, parts[1])
        except ValueError as exc:
            return tg.send(chat_id, esc(str(exc)), kb_cancel("a:admins"))
        clear_state(conn, tid)
        return tg.send(chat_id, f"Admin added.\n<code>{esc(new_id)}</code>", kb_admin(conn))
    if text.startswith("/"):
        clear_state(conn, tid)
        return tg.send(chat_id, home_screen(conn, user), kb_user(conn, user["telegram_id"]))
    if state != "broadcast" and not str(state).startswith("wd_") and not str(state).startswith("pay_") and not is_admin(conn, tid):
        clear_state(conn, tid)
        return tg.send(chat_id, home_screen(conn, user), kb_user(conn, user["telegram_id"]))
    try:
        if state == "add_admin":
            if not is_owner(conn, tid):
                clear_state(conn, tid)
                raise ValueError("Only the owner can add an admin.")
            new_id = add_extra_admin(conn, text)
            clear_state(conn, tid)
            return tg.send(chat_id, f"Admin added.\n<code>{esc(new_id)}</code>", kb_admin(conn))
        if str(state).startswith("wd_acct_"):
            kind = str(state).split("wd_acct_", 1)[1]
            if kind not in PAY_BY:
                raise ValueError("Unknown withdrawal method.")
            value = parse_pay(kind, text)
            save_pay(conn, user["id"], kind, value)
            s = user_stats(conn, user["id"])
            minimum = int(setting(conn, "min_payout_micro", "50000000"))
            if s["balance_micro"] < minimum:
                clear_state(conn, tid)
                return tg.send(
                    chat_id,
                    f"{emo('ok')}  <b>{PAY_BY[kind]['title']} saved</b>\n"
                    "┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
                    f"Account: <code>{esc(value)}</code>\n"
                    f"Available: <b>{format_usd(s['balance_micro'])}</b>\n"
                    f"Minimum: <b>{format_usd(minimum)}</b>\n\n"
                    f"Reach at least <b>{format_usd(minimum)}</b> to request a withdrawal.",
                    inline([[{"text": "Back", "callback_data": "u:wd", "style": "primary"}]]),
                )
            set_state(conn, tid, "wd_amount", {"method": kind})
            return tg.send(
                chat_id,
                f"{emo('ok')}  <b>{PAY_BY[kind]['title']} saved</b>\n"
                "┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
                f"Account: <code>{esc(value)}</code>\n"
                f"Available: <b>{format_usd(s['balance_micro'])}</b>\n"
                f"Minimum: <b>{format_usd(minimum)}</b>\n\n"
                f"Send the amount to withdraw.\nExample  <b>{max(1, minimum // MICRO)}</b>",
                kb_cancel("u:wd"),
            )
        if state == "wd_amount":
            kind = payload.get("method")
            saved = pay_map(conn, user["id"]).get(kind)
            if kind not in PAY_BY or not saved:
                raise ValueError("Add that payment method first.")
            amount = dollars_to_micro(text)
            s = user_stats(conn, user["id"])
            minimum = int(setting(conn, "min_payout_micro", "50000000"))
            if amount < minimum:
                raise ValueError(f"Minimum payout is {format_usd(minimum)}.")
            if amount > s["balance_micro"]:
                raise ValueError(f"Insufficient balance. Available: {format_usd(s['balance_micro'])}.")
            payload["amount_micro"] = amount
            payload["token"] = secrets.token_urlsafe(12)
            set_state(conn, tid, "wd_confirm", payload)
            try:
                tk_rate = float(setting(conn, "tk_rate", "125") or 125)
            except ValueError:
                tk_rate = 125.0
            pay_meta = PAY_BY[kind]
            method_badge = f"{emo(pay_meta['icon'])} {pay_meta['title']}"
            confirm_text = (
                f"{emo('cash')}  <b>WITHDRAWAL CONFIRMATION</b>\n"
                "───────────────────\n"
                f"💰 <b>Amount:</b> <code>{format_usd(amount)}</code> ({_format_usdt(amount)} USDT / {_format_tk(amount, tk_rate)} TK)\n"
                f"🏦 <b>Method:</b> {method_badge}\n"
                f"📥 <b>Account:</b> <code>{esc(saved)}</code>\n"
                "───────────────────\n"
                "<i>Review your payout details carefully before confirming.</i>"
            )
            return tg.send(
                chat_id,
                confirm_text,
                inline([
                    [btn("Confirm Withdraw", "u:wdgo", "success", "ok")],
                    [btn("Cancel", "u:wd", "danger", "cross")],
                ]),
            )
        if state.startswith("pay_"):
            kind = state.split("_", 1)[1]
            if kind not in PAY_BY:
                raise ValueError("Unknown payment window.")
            value = parse_pay(kind, text)
            save_pay(conn, user["id"], kind, value)
            clear_state(conn, tid)
            body, markup = pay_window(conn, user, kind)
            return tg.send(chat_id, body, markup)
        if state == "panel_api_name":
            set_state(conn, tid, "panel_api_url", {"name": text.strip()[:80]})
            return tg.send(
                chat_id,
                "Send the API Base URL or full link (<b>http://</b> or <b>https://</b>).\n"
                "Example: <code>https://www.ivasms.com/api/v1</code>",
                kb_cancel("a:panels"),
            )
        if state == "panel_api_url":
            raw = text.strip()
            if not raw.lower().startswith(("http://", "https://")):
                return tg.send(chat_id, "Send the API link. It must start with <b>http://</b> or <b>https://</b>.", kb_cancel("a:panels"))
            tok, url = _split_api_link("", raw)
            if tok:
                p = add_panel(conn, payload.get("name"), "api_token", tok, url)
                ok, msg = _test_api_panel(conn, p)
                clear_state(conn, tid)
                badge = f"✅ {esc(msg)}" if ok else f"⚠️ {esc(msg)}"
                return tg.send(chat_id, f"Panel saved: <b>{esc(p['name'])}</b>\nConnection: <b>{badge}</b>", panels_kb(conn))
            payload["base_url"] = url or raw
            set_state(conn, tid, "panel_api_token", payload)
            return tg.send(chat_id, "Send the API key / token (e.g. <code>sk_live_...</code>).", kb_cancel("a:panels"))
        if state == "panel_api_token":
            p = add_panel(conn, payload.get("name"), "api_token", text, payload.get("base_url", ""))
            ok, msg = _test_api_panel(conn, p)
            clear_state(conn, tid)
            badge = f"✅ {esc(msg)}" if ok else f"⚠️ {esc(msg)}"
            return tg.send(chat_id, f"Panel saved: <b>{esc(p['name'])}</b>\nConnection: <b>{badge}</b>", panels_kb(conn))
        if state == "panel_up_name":
            set_state(conn, tid, "panel_up_url", {"name": text.strip()[:80]})
            return tg.send(chat_id, "Send the panel URL, <b>http://</b> or <b>https://</b>, or <b>skip</b>.", kb_cancel("a:panels"))
        if state == "panel_up_url":
            payload["base_url"] = "" if text.strip().lower() == "skip" else text.strip()
            set_state(conn, tid, "panel_up_user", payload)
            return tg.send(chat_id, "Send the panel username.", kb_cancel("a:panels"))
        if state == "panel_up_user":
            payload["username"] = text.strip()[:80]
            set_state(conn, tid, "panel_up_pass", payload)
            return tg.send(chat_id, "Send the panel password.", kb_cancel("a:panels"))
        if state == "panel_up_pass":
            p = add_panel(conn, payload.get("name"), "user_pass", text, payload.get("base_url", ""), payload.get("username", ""))
            clear_state(conn, tid)
            return tg.send(chat_id, f"Panel saved: <b>{esc(p['name'])}</b>", panels_kb(conn))
        if state == "up_flow":
            step = payload.get("step")
            cid = int(payload.get("target_cid") or payload.get("cid") or 0)
            back = f"a:c:{cid}" if cid else "a:numbers"
            if (text or "").strip().lower() == "cancel":
                buf_path = str(payload.get("buf_file") or "").strip()
                if buf_path and Path(buf_path).exists():
                    try:
                        Path(buf_path).unlink()
                    except OSError:
                        pass
                clear_state(conn, tid)
                board = country_board(conn, cid) if cid else None
                text_out, markup = board if board else numbers_board(conn)
                return tg.send(chat_id, text_out, markup)
            if step == "service":
                service = text.strip()[:40]
                if len(service) < 2 or "<" in service or ">" in service:
                    raise ValueError("Send a valid service name (2 to 40 characters).")
                app = one(conn, "SELECT * FROM applications WHERE lower(name)=lower(?)", (service,))
                if not app:
                    app = add_application(conn, service, 0)
                payload["app_id"] = int(app["id"])
                payload["app_name"] = app["name"]
                if payload.get("cid"):
                    src_c = country_row(conn, int(payload["cid"]))
                    if not src_c:
                        raise ValueError("Country not found.")
                    if int(src_c["application_id"]) == int(app["id"]):
                        target = src_c
                    else:
                        target = one(conn, "SELECT * FROM countries WHERE application_id=? AND lower(name)=lower(?)", (app["id"], src_c["name"]))
                        if not target:
                            cur = conn.execute(
                                "INSERT INTO countries(application_id,name,dial,prefix,rate_micro,draw_count,is_active,show_cc,icon,created_at) VALUES(?,?,?,?,0,1,1,1,?,?)",
                                (int(app["id"]), src_c["name"], src_c["dial"], src_c["prefix"], src_c["icon"], now()),
                            )
                            target = one(conn, "SELECT * FROM countries WHERE id=?", (cur.lastrowid,))
                    payload["target_cid"] = int(target["id"])
                    payload["country_name"] = target["name"]
                    payload["step"] = "rate"
                    set_state(conn, tid, "up_flow", payload)
                    t, kb = _up_rate_prompt(app["name"], target["name"], back)
                    return tg.send(chat_id, t, kb)
                payload["step"] = "country"
                set_state(conn, tid, "up_flow", payload)
                t, kb = _up_country_prompt(conn, app)
                return tg.send(chat_id, t, kb)
            if step == "country":
                cname = text.strip()[:40]
                if len(cname) < 2 or "<" in cname or ">" in cname:
                    raise ValueError("Send a valid country name (2 to 40 characters).")
                app_id = int(payload.get("app_id") or 0)
                app_name = str(payload.get("app_name") or "Service")
                target = one(conn, "SELECT * FROM countries WHERE application_id=? AND lower(name)=lower(?)", (app_id, cname))
                if not target:
                    iso, plain = _iso_flag("", cname)
                    dial = _dial_from_iso(iso)
                    flag_val = _flag_id("", plain) or (plain if plain != "🏳️" else "")
                    cur = conn.execute(
                        "INSERT INTO countries(application_id,name,dial,rate_micro,draw_count,is_active,show_cc,icon,created_at) VALUES(?,?,?,0,1,1,1,?,?)",
                        (app_id, cname, dial, flag_val, now()),
                    )
                    target = one(conn, "SELECT * FROM countries WHERE id=?", (cur.lastrowid,))
                payload["target_cid"] = int(target["id"])
                payload["country_name"] = target["name"]
                payload["step"] = "rate"
                set_state(conn, tid, "up_flow", payload)
                t, kb = _up_rate_prompt(app_name, target["name"], back)
                return tg.send(chat_id, t, kb)
            if step == "rate":
                rate_micro = dollars_to_micro(text)
                if rate_micro < 0:
                    raise ValueError("Send a valid OTP rate (example: 0.045 or 0.01).")
                payload["rate_micro"] = rate_micro
                payload["step"] = "draw_count"
                set_state(conn, tid, "up_flow", payload)
                t, kb = _up_draw_count_prompt(str(payload.get("app_name") or ""), str(payload.get("country_name") or ""), back)
                return tg.send(chat_id, t, kb)
            if step == "draw_count":
                raw = text.strip()
                if not re.fullmatch(r"\d{1,2}", raw) or not (1 <= int(raw) <= 20):
                    raise ValueError("Send how many numbers per user (1 to 20). Example: 1 or 4.")
                payload["draw_count"] = int(raw)
                return _finish_up_flow_to_upload(conn, tg, chat_id, tid, payload)
            if step == "upload":
                return take_upload(conn, tg, chat_id, tid, text, "up_flow", payload)
        if state == "cn_add":
            step = payload.get("step")
            back = f"a:n:{payload.get('app')}" if payload.get("app") else "a:numbers"
            if step == "service":
                service = text.strip()[:40]
                if len(service) < 2 or "<" in service or ">" in service:
                    raise ValueError("Send the application name.")
                app = one(conn, "SELECT id FROM applications WHERE lower(name)=lower(?)", (service,))
                if not app:
                    app = add_application(conn, service, 0)
                payload["app"] = app["id"]
                payload["app_name"] = service
                payload["step"] = "name"
                set_state(conn, tid, "cn_add", payload)
                return tg.send(chat_id, f"{emo('phone')}  <b>{esc(service)}</b>\n┈┈┈┈┈┈┈┈┈┈┈┈┈\nSend the country name.\nExample <b>Bangladesh</b>.", kb_cancel(back))
            if step == "name":
                name = text.strip()[:40]
                if len(name) < 2 or "<" in name or ">" in name:
                    raise ValueError("Send a country name, 2 to 40 characters.")
                payload["name"] = name
                payload["step"] = "flag"
                set_state(conn, tid, "cn_add", payload)
                return tg.send(chat_id, f"{emo('spark')}  <b>{esc(name)}</b>\n┈┈┈┈┈┈┈┈┈┈┈┈┈\nSend a premium flag sticker, a normal flag emoji, or <b>skip</b>.", kb_cancel(back))
            if step == "flag":
                icon = _take_flag(text, sticker_id, entities)
                if icon is None:
                    raise ValueError("Send a premium flag sticker, a normal flag emoji, or skip.")
                payload["flag"] = icon
                payload["step"] = "dial"
                set_state(conn, tid, "cn_add", payload)
                return tg.send(chat_id, "Send the country code, example <b>880</b>.\nType <b>skip</b> if there is none.", kb_cancel(back))
            if step == "dial":
                raw = text.strip().lower()
                if raw == "skip":
                    payload["dial"] = ""
                else:
                    digits = re.sub(r"\D", "", raw)
                    if not digits or len(digits) > 4:
                        raise ValueError("Send 1 to 4 digits, or skip.")
                    payload["dial"] = digits
                payload["step"] = "logo"
                set_state(conn, tid, "cn_add", payload)
                return tg.send(chat_id, "Send the application premium sticker, or <b>skip</b>.", kb_cancel(back))
            if step == "logo":
                if (text or "").strip().lower() == "skip":
                    icon = ""
                else:
                    icon = sticker_id if str(sticker_id).isdigit() else ""
                    if not icon:
                        for ent in entities or []:
                            cid = str(ent.get("custom_emoji_id") or "")
                            if ent.get("type") == "custom_emoji" and cid.isdigit():
                                icon = cid
                                break
                    if not icon:
                        raise ValueError("Send the application sticker, or skip.")
                if icon:
                    conn.execute("UPDATE applications SET icon=? WHERE id=?", (icon, int(payload["app"])))
                payload["step"] = "rate"
                set_state(conn, tid, "cn_add", payload)
                return tg.send(chat_id, f"{emo('cash')}  <b>OTP Rate</b>\n┈┈┈┈┈┈┈┈┈┈┈┈┈\nHow much <b>OTP Rate ($)</b> should <b>{esc(payload.get('name'))}</b> pay per OTP?\nExample: <b>0.045</b> or <b>0.01</b>", kb_cancel(back))
            if step == "rate":
                rate_micro = dollars_to_micro(text)
                if rate_micro < 0:
                    raise ValueError("Send a valid OTP rate (example: 0.045).")
                payload["rate_micro"] = rate_micro
                payload["step"] = "draw_count"
                set_state(conn, tid, "cn_add", payload)
                return tg.send(chat_id, f"{emo('sim')}  <b>Numbers Per User</b>\n┈┈┈┈┈┈┈┈┈┈┈┈┈\nHow many numbers should a user get at once in <b>Get Number</b>?\nSend a number from <b>1</b> to <b>20</b> (e.g. <b>1</b>, <b>2</b>, <b>4</b>):", kb_cancel(back))
            if step == "draw_count":
                raw = text.strip()
                if not re.fullmatch(r"\d{1,2}", raw) or not (1 <= int(raw) <= 20):
                    raise ValueError("Send how many numbers per user (1 to 20). Example: 1 or 4.")
                draw_cnt = int(raw)
                cur = conn.execute(
                    "INSERT INTO countries(application_id,name,dial,rate_micro,draw_count,is_active,show_cc,icon,created_at) VALUES(?,?,?,?,?,1,1,?,?)",
                    (int(payload["app"]), payload.get("name"), payload.get("dial") or "", int(payload.get("rate_micro") or 0), draw_cnt, payload.get("flag") or "", now()),
                )
                payload["id"] = cur.lastrowid
                payload["step"] = "upload"
                set_state(conn, tid, "cn_add", payload)
                return tg.send(chat_id, upload_prompt(conn, cur.lastrowid), kb_cancel(f"a:c:{cur.lastrowid}"))
            if step == "upload":
                return take_upload(conn, tg, chat_id, tid, text, "cn_add", payload)
        if state == "cn_up":
            return take_upload(conn, tg, chat_id, tid, text, "cn_up", payload)
        if state == "cn_draw_count":
            cid = int(payload.get("id") or 0)
            raw = text.strip()
            if not re.fullmatch(r"\d{1,2}", raw) or not (1 <= int(raw) <= 20):
                raise ValueError("Send a whole number from 1 to 20.")
            conn.execute("UPDATE countries SET draw_count=? WHERE id=?", (int(raw), cid))
            clear_state(conn, tid)
            board = country_board(conn, cid)
            text_out, markup = board if board else numbers_board(conn)
            return tg.send(chat_id, text_out, markup)
        if state == "cn_extra":
            cid = int(payload.get("id") or 0)
            if (text or "").strip().lower() == "cancel":
                release_draft(conn, cid)
                clear_state(conn, tid)
                board = country_board(conn, cid)
                text_out, markup = board if board else numbers_board(conn)
                return tg.send(chat_id, text_out, markup)
            country = country_row(conn, cid)
            if not country:
                raise ValueError("Country not found.")
            src_file = str((payload or {}).get("file_name") or "").strip()[:120] or "Manual Paste"
            seen, added, _dup, _skip, kept, otp_skipped = store_numbers(conn, country, text, held=1, source_file=src_file)
            if not seen:
                raise ValueError("No numbers found. One number per line, or send a .txt file.")
            clock = {"id": cid, **fresh_clock()}
            set_state(conn, tid, "cn_time", clock)
            board = time_view(clock)
            skipped_line = ""
            if otp_skipped:
                skipped_line = f"\n{emo('cross')}  Already OTP skipped  ·  <b>{format_count(len(otp_skipped))}</b>\n"
            return tg.send(chat_id, f"{emo('ok')}  <b>{added}</b> waiting for a time.{skipped_line}\n\n" + board[0], board[1])
        if state == "cn_flag":
            cid = int(payload.get("id") or 0)
            icon = _take_flag(text, sticker_id, entities)
            if icon is None:
                raise ValueError("Send a premium flag sticker, a normal flag emoji, or skip.")
            conn.execute("UPDATE countries SET icon=? WHERE id=?", (icon, cid))
            clear_state(conn, tid)
            board = country_board(conn, cid)
            text_out, markup = board if board else numbers_board(conn)
            return tg.send(chat_id, text_out, markup)
        if state == "app_logo":
            icon = sticker_id if str(sticker_id).isdigit() else ""
            if not icon:
                for ent in entities or []:
                    eid = str(ent.get("custom_emoji_id") or "")
                    if ent.get("type") == "custom_emoji" and eid.isdigit():
                        icon = eid
                        break
            if not icon:
                raise ValueError("Send the service sticker.")
            conn.execute("UPDATE applications SET icon=? WHERE id=?", (icon, int(payload.get("id") or 0)))
            clear_state(conn, tid)
            text_out, markup = logos_board(conn)
            return tg.send(chat_id, text_out, markup)
        if state == "app_make":
            service = text.strip()[:40]
            if len(service) < 2 or "<" in service or ">" in service:
                raise ValueError("Send the service name.")
            app = one(conn, "SELECT id FROM applications WHERE lower(name)=lower(?)", (service,))
            if not app:
                app = add_application(conn, service, int(setting(conn, "otp_rate_micro", "45000") or 45000))
            set_state(conn, tid, "app_logo", {"id": app["id"]})
            return tg.send(chat_id, f"Send the sticker for <b>{esc(service)}</b>.", kb_cancel("a:logos"))
        if state == "ah_custom":
            cid = int(payload.get("id") or 0)
            if (text or "").strip().lower() == "cancel":
                clear_state(conn, tid)
                board = hide_board(conn, cid)
                text_out, markup = board if board else numbers_board(conn)
                return tg.send(chat_id, text_out, markup)
            parts = re.split(r"\s*[-–—]+\s*", text.strip(), maxsplit=1)
            times = []
            for piece in parts:
                match = re.match(r"^(\d{1,2}):(\d{2})", piece.strip())
                if match:
                    times.append(int(match.group(1)) % 24)
            if len(times) != 2:
                raise ValueError("Use 6:00-7:00.")
            hide_at = queue_hide(conn, cid, times[0], times[1])
            clear_state(conn, tid)
            return tg.send(
                chat_id,
                f"{emo('ok')}  <b>Auto Hide set</b>\nHides at <b>{hide_at.strftime('%I:%M %p').lstrip('0')}</b> Bangladesh.",
                inline([[btn("Schedules", "a:jobs", "primary", "cal")], [btn("← Country", f"a:c:{cid}", "danger", "cross")]]),
            )
        if state == "cn_rate":
            cid = int(payload.get("id") or 0)
            conn.execute("UPDATE countries SET rate_micro=? WHERE id=?", (dollars_to_micro(text), cid))
            clear_state(conn, tid)
            board = country_board(conn, cid)
            text_out, markup = board if board else numbers_board(conn)
            return tg.send(chat_id, text_out, markup)
        if state == "cn_dial":
            cid = int(payload.get("id") or 0)
            raw = text.strip().lower()
            dial = "" if raw == "skip" else re.sub(r"\D", "", raw)
            if raw != "skip" and (not dial or len(dial) > 4):
                raise ValueError("Send 1 to 4 digits, or skip.")
            conn.execute("UPDATE countries SET dial=? WHERE id=?", (dial, cid))
            clear_state(conn, tid)
            board = country_board(conn, cid)
            text_out, markup = board if board else numbers_board(conn)
            return tg.send(chat_id, text_out, markup)
        if state == "cn_pfx":
            cid = int(payload.get("id") or 0)
            raw = text.strip().lower()
            if raw in {"free", "skip", "none", "clear"}:
                prefix = ""
            else:
                prefix = re.sub(r"\D", "", raw)
                if not prefix or len(prefix) > 6:
                    raise ValueError("Send 1 to 6 digits, or free.")
            conn.execute("UPDATE countries SET prefix=? WHERE id=?", (prefix, cid))
            clear_state(conn, tid)
            board = country_board(conn, cid)
            text_out, markup = board if board else numbers_board(conn)
            return tg.send(chat_id, text_out, markup)
        if state == "cn_name":
            cid = int(payload.get("id") or 0)
            name = text.strip()[:40]
            if len(name) < 2 or "<" in name or ">" in name:
                raise ValueError("Send a country name, 2 to 40 characters.")
            conn.execute("UPDATE countries SET name=? WHERE id=?", (name, cid))
            clear_state(conn, tid)
            board = country_board(conn, cid)
            text_out, markup = board if board else numbers_board(conn)
            return tg.send(chat_id, text_out, markup)
        if state == "set_min":
            set_setting(conn, "min_payout_micro", str(dollars_to_micro(text)))
            clear_state(conn, tid)
            return tg.send(chat_id, "Minimum payout updated.", kb_admin(conn))
        if state == "set_dry":
            raw = text.strip()
            if not re.fullmatch(r"\d{1,5}", raw):
                raise ValueError("Send a whole number from 1 to 10000. Example 100.")
            limit = int(raw)
            if not 1 <= limit <= 10000:
                raise ValueError("Send a whole number from 1 to 10000. Example 100.")
            set_setting(conn, "dry_limit", str(limit))
            clear_state(conn, tid)
            state_word = "ON" if setting(conn, "dry_on", "0") == "1" else "OFF"
            return tg.send(
                chat_id,
                f"Limit saved · <b>{format_count(limit)}</b>.\nAuto-block is <b>{state_word}</b>.",
                inline([[btn("« Settings", "a:set", "danger", "gear")]]),
            )
        if state == "set_rate":
            set_setting(conn, "otp_rate_micro", str(dollars_to_micro(text)))
            clear_state(conn, tid)
            return tg.send(chat_id, "OTP rate updated.", kb_admin(conn))
        if state == "set_ref_pct":
            raw = text.strip().rstrip("%").replace(",", "")
            try:
                pct = float(raw)
            except ValueError as exc:
                raise ValueError("Send a percentage from 0 to 100. Example: 10") from exc
            if not (0.0 <= pct <= 100.0):
                raise ValueError("Send a percentage from 0 to 100. Example: 10")
            clean_pct = str(int(round(pct))) if abs(pct - round(pct)) < 1e-9 else f"{pct:.2f}".rstrip("0").rstrip(".")
            set_setting(conn, "ref_pct", clean_pct)
            clear_state(conn, tid)
            return tg.send(chat_id, f"{emo('ok')}  Referral commission set to <b>{esc(clean_pct)}%</b>.", kb_admin(conn))
        if state == "btn_name":
            idx = int(payload.get("i", -1))
            rows = load_menu(conn)
            if not 0 <= idx < len(rows):
                raise ValueError("That button is not available.")
            label = _clean_label(text, entities)
            if not label:
                raise ValueError("Send the button name, 1 to 24 characters.")
            if label.lower() == "admin console":
                raise ValueError("That name is reserved for the admin panel.")
            rows[idx]["label"] = label
            save_menu(conn, rows)
            clear_state(conn, tid)
            board, markup = buttons_board(conn)
            return tg.send(chat_id, f"Name saved.\n<b>{esc(label)}</b>\n\n{board}", markup)
        if state == "btn_emoji":
            idx = int(payload.get("i", -1))
            rows = load_menu(conn)
            if not 0 <= idx < len(rows):
                raise ValueError("That button is not available.")
            eid = sticker_id if str(sticker_id).isdigit() and 10 <= len(str(sticker_id)) <= 22 else ""
            if not eid:
                for ent in entities or []:
                    cid = str(ent.get("custom_emoji_id") or "")
                    if ent.get("type") == "custom_emoji" and cid.isdigit() and 10 <= len(cid) <= 22:
                        eid = cid
                        break
            if not eid:
                raise ValueError("Send the premium sticker.")
            rows[idx]["icon"] = eid
            save_menu(conn, rows)
            clear_state(conn, tid)
            board, markup = buttons_board(conn)
            return tg.send(chat_id, f"Sticker saved.\n<b>{esc(rows[idx]['label'])}</b>\n\n{board}", markup)
        if state == "set_btn":
            idx = int(payload.get("i", -1))
            rows = load_menu(conn)
            eid = sticker_id if str(sticker_id).isdigit() and 10 <= len(str(sticker_id)) <= 22 else ""
            if not eid:
                for ent in entities or []:
                    cid = str(ent.get("custom_emoji_id") or "")
                    if ent.get("type") == "custom_emoji" and cid.isdigit() and 10 <= len(cid) <= 22:
                        eid = cid
                        break
            label = _clean_label(text, entities)
            if idx == -1:
                go = payload.get("go")
                if go not in ACTIONS:
                    raise ValueError("Pick what the button opens.")
                if not label:
                    raise ValueError("Send the button name first.")
                rows.append({"go": go, "label": label, "icon": eid or ICONS["spark"][0], "style": "primary"})
                payload["i"] = len(rows) - 1
                set_state(conn, tid, "set_btn", payload)
            else:
                if not 0 <= idx < len(rows):
                    raise ValueError("That button is not available.")
                if label:
                    rows[idx]["label"] = label
                if eid:
                    rows[idx]["icon"] = eid
            if not label and not eid:
                return tg.send(chat_id, "Send a name, or send a premium sticker by itself.", kb_cancel("a:btns"))
            if len(rows) > 12:
                raise ValueError("Maximum 12 buttons.")
            save_menu(conn, rows)
            saved = rows[payload["i"] if idx == -1 else idx]
            note = "Sticker saved." if eid and not label else "Name saved." if label and not eid else "Name and sticker saved."
            return tg.send(chat_id, f"{note}\n<b>{esc(saved['label'])}</b>\nSend another name or sticker, or tap Back.", kb_user(conn, tid))
        if state == "set_auto":
            msg = message_html(text, entities)
            plain = re.sub(r"<[^>]+>", "", msg)
            if len(plain.strip()) < 2:
                raise ValueError("Send the auto broadcast text. Premium stickers are kept.")
            set_setting(conn, "auto_text", msg)
            clear_state(conn, tid)
            return tg.send(chat_id, "Auto broadcast message saved.", kb_admin(conn))
        if state == "set_automin":
            minutes = int(text.strip())
            if minutes < 30 or minutes > 1440:
                raise ValueError("Use 30 to 1440 minutes.")
            set_setting(conn, "auto_every", str(minutes))
            clear_state(conn, tid)
            return tg.send(chat_id, f"Auto broadcast every {minutes} minutes.", kb_admin(conn))
        if state == "set_welcome":
            set_setting(conn, "welcome", text[:1000])
            clear_state(conn, tid)
            return tg.send(chat_id, "Welcome message updated.", kb_admin(conn))
        if state == "set_backup_chat":
            raw = text.strip()
            if raw == "-" or raw.lower() == "clear":
                set_setting(conn, "backup_chat", "")
                clear_state(conn, tid)
                body, markup = admin_backup_view(conn, notice="Backup group cleared.", notice_ok=True)
                return tg.send(chat_id, body, markup)
            target_id = ""
            title = ""
            if re.fullmatch(r"-?\d{6,20}", raw):
                target_id = raw
                res = tg.call("getChat", {"chat_id": int(target_id)})
                if res.get("ok"):
                    title = str((res.get("result") or {}).get("title") or "").strip()
            elif raw.startswith("@") and len(raw) >= 5:
                res = tg.call("getChat", {"chat_id": raw})
                if not res.get("ok"):
                    raise ValueError("Could not find that group/channel. Add the bot there first or send numeric -100... ID.")
                chat_obj = res.get("result") or {}
                target_id = str(chat_obj.get("id") or "")
                title = str(chat_obj.get("title") or "").strip()
            else:
                raise ValueError("Send a numeric Chat ID (like -1001234567890), @username, or forward a channel message.")
            if not re.fullmatch(r"-?\d{6,20}", target_id):
                raise ValueError("Invalid chat ID.")
            set_setting(conn, "backup_chat", target_id)
            set_setting(conn, "backup_on", "1")
            set_setting(conn, "backup_last", "0")
            clear_state(conn, tid)
            note = f"Saved backup group: {title} ({target_id})" if title else f"Saved backup group: {target_id}. Make sure the bot is Admin there."
            body, markup = admin_backup_view(conn, notice=note, notice_ok=True)
            return tg.send(chat_id, body, markup)
        if state == "set_wd_chat":
            raw = text.strip()
            if raw == "-" or raw.lower() == "clear":
                set_setting(conn, "wd_chat", "")
                set_setting(conn, "wd_chat_title", "")
                clear_state(conn, tid)
                body, markup = admin_withdraw_db_view(conn, notice="Withdraw group cleared.", notice_ok=True)
                return tg.send(chat_id, body, markup)
            fwd_chat = (payload or {}).get("fwd_chat")
            resolved = _resolve_chat_target(tg, raw, fwd_chat)
            target_id = str((resolved or {}).get("chat_id") or "").strip()
            title = str((resolved or {}).get("title") or "").strip()
            if not re.fullmatch(r"-?\d{6,20}", target_id):
                raise ValueError("Send a numeric Chat ID (like -1001234567890), @username, link, or forward a message from your Withdraw Group.")
            set_setting(conn, "wd_chat", target_id)
            if title:
                set_setting(conn, "wd_chat_title", title[:80])
            clear_state(conn, tid)
            note = f"Withdraw group saved: {title} ({target_id})" if title else f"Withdraw group Chat ID saved: {target_id}"
            body, markup = admin_withdraw_db_view(conn, notice=note, notice_ok=True)
            return tg.send(chat_id, body, markup)
        if state == "set_wd_name":
            raw = text.strip()
            val = "" if raw == "-" or raw.lower() == "clear" else raw[:80]
            set_setting(conn, "wd_chat_title", val)
            clear_state(conn, tid)
            note = f"Withdraw group name saved: {val}" if val else "Withdraw group name cleared."
            body, markup = admin_withdraw_db_view(conn, notice=note, notice_ok=True)
            return tg.send(chat_id, body, markup)
        if state == "set_rec_chat":
            raw = text.strip()
            if raw == "-" or raw.lower() == "clear":
                set_setting(conn, "rec_chat", "")
                set_setting(conn, "rec_chat_title", "")
                clear_state(conn, tid)
                body, markup = admin_recovery_view(conn, notice="Recovery group cleared.", notice_ok=True)
                return tg.send(chat_id, body, markup)
            fwd_chat = (payload or {}).get("fwd_chat")
            resolved = _resolve_chat_target(tg, raw, fwd_chat)
            target_id = str((resolved or {}).get("chat_id") or "").strip()
            title = str((resolved or {}).get("title") or "").strip()
            if not re.fullmatch(r"-?\d{6,20}", target_id):
                raise ValueError("Send a numeric Chat ID (like -1001234567890), @username, link, or forward a message from your Recovery Group.")
            set_setting(conn, "rec_chat", target_id)
            if title:
                set_setting(conn, "rec_chat_title", title[:80])
            set_setting(conn, "rec_on", "1")
            set_setting(conn, "rec_last", "0")
            clear_state(conn, tid)
            note = f"Recovery group saved: {title} ({target_id})" if title else f"Recovery group Chat ID saved: {target_id}"
            body, markup = admin_recovery_view(conn, notice=note, notice_ok=True)
            return tg.send(chat_id, body, markup)
        if state == "set_rec_name":
            raw = text.strip()
            val = "" if raw == "-" or raw.lower() == "clear" else raw[:80]
            set_setting(conn, "rec_chat_title", val)
            clear_state(conn, tid)
            note = f"Recovery group name saved: {val}" if val else "Recovery group name cleared."
            body, markup = admin_recovery_view(conn, notice=note, notice_ok=True)
            return tg.send(chat_id, body, markup)
        if state == "rec_restore":
            raw_text = (text or "").strip()
            if not raw_text:
                raise ValueError("Please upload the .json Recovery File.")
            summary = restore_recovery_payload(conn, raw_text.encode("utf-8"))
            clear_state(conn, tid)
            return tg.send(chat_id, _recovery_restore_text(summary, "Pasted JSON"), _recovery_done_kb())
        if state == "add_channel":
            fwd_chat = (payload or {}).get("fwd_chat")
            resolved = _resolve_chat_target(tg, text, fwd_chat)
            if not resolved:
                raise ValueError("Send a channel link (https://t.me/...), @username, numeric Chat ID (-100...), or forward a message from the channel.")
            if not resolved.get("chat_id") and resolved.get("url"):
                set_state(conn, tid, "add_channel_id", {"url": resolved["url"], "title": resolved.get("title") or ""})
                return tg.send(
                    chat_id,
                    f"{emo('mega')}  Link saved: <b>{esc(resolved['url'])}</b>\n\n"
                    "Because this is a private invite link, send the channel's numeric Chat ID (<code>-100...</code>) or forward any message from that channel so the bot can verify members:",
                    kb_cancel("a:chan"),
                )
            chs = get_channels(conn)
            chs.append(resolved)
            save_channels(conn, chs)
            clear_state(conn, tid)
            t, kb = admin_channels_view(conn, notice="Channel added.")
            return tg.send(chat_id, t, kb)
        if state == "add_channel_id":
            fwd_chat = (payload or {}).get("fwd_chat")
            resolved = _resolve_chat_target(tg, text, fwd_chat)
            if not resolved or not re.fullmatch(r"-?\d{6,20}", str(resolved.get("chat_id") or "")):
                raise ValueError("Send a valid numeric Chat ID (like -1001234567890) or forward a message from that channel.")
            chs = get_channels(conn)
            chs.append({
                "url": str((payload or {}).get("url") or resolved.get("url") or ""),
                "chat_id": str(resolved["chat_id"]),
                "title": str(resolved.get("title") or (payload or {}).get("title") or ""),
            })
            save_channels(conn, chs)
            clear_state(conn, tid)
            t, kb = admin_channels_view(conn, notice="Private channel added.")
            return tg.send(chat_id, t, kb)
        if state == "set_otp_group":
            if (text or "").strip() == "-":
                set_setting(conn, "otp_group", "")
                set_setting(conn, "otp_chat", "")
                clear_state(conn, tid)
                t, kb = admin_channels_view(conn, notice="OTP Group cleared.")
                return tg.send(chat_id, t, kb)
            fwd_chat = (payload or {}).get("fwd_chat")
            resolved = _resolve_chat_target(tg, text, fwd_chat)
            if not resolved:
                raise ValueError("Send a group link (https://t.me/...), @username, numeric Chat ID (-100...), or forward a message from the OTP group.")
            if resolved.get("url"):
                set_setting(conn, "otp_group", resolved["url"])
            if re.fullmatch(r"-?\d{6,20}", str(resolved.get("chat_id") or "")):
                set_setting(conn, "otp_chat", str(resolved["chat_id"]))
            clear_state(conn, tid)
            t, kb = admin_channels_view(conn, notice="OTP Group updated.")
            return tg.send(chat_id, t, kb)
        text_keys = {
            "set_company": "company",
            "set_support": "support",
            "set_developer": "developer",
            "set_traffic_link": "traffic_link",
            "set_referral": "referral",
        }
        if state in text_keys:
            value = "" if text.strip() == "-" else text.strip()[:200]
            set_setting(conn, text_keys[state], value)
            clear_state(conn, tid)
            return tg.send(chat_id, "Saved.", kb_admin(conn))
        if state == "uview_target":
            target = find_user_for_view(conn, text)
            clear_state(conn, tid)
            card_text, card_kb = admin_user_az_card(conn, target)
            return tg.send(chat_id, card_text, card_kb)
        if state == "bal_target":
            target = find_user_by_ref(conn, text)
            clear_state(conn, tid)
            card_text, card_kb = admin_balance_card(conn, target)
            return tg.send(chat_id, card_text, card_kb)
        if state == "bal_amount":
            op = payload.get("op")
            target = one(conn, "SELECT * FROM users WHERE id=?", (int(payload.get("uid") or 0),))
            if not target or op not in {"add", "sub"}:
                raise ValueError("Balance session expired.")
            amount = dollars_to_micro(text)
            if amount <= 0:
                raise ValueError("Send an amount greater than 0.")
            cur_bal = balance(conn, target["id"])
            if op == "sub" and amount > cur_bal:
                raise ValueError(f"Insufficient user balance. Current: {format_usd(cur_bal)}.")
            delta = amount if op == "add" else -amount
            tx_type = "admin_credit" if op == "add" else "admin_debit"
            key = f"admin-bal:{target['id']}:{int(time.time() * 1000)}:{secrets.token_hex(4)}"
            add_tx(conn, target["id"], tx_type, delta, key, f"admin:{tid}")
            new_bal = balance(conn, target["id"])
            try:
                tk_rate = float(setting(conn, "tk_rate", "125") or 125)
            except ValueError:
                tk_rate = 125.0
            if op == "add":
                user_msg = (
                    f"{emo('ok')}  <b>Balance Added</b>\n"
                    "┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
                    f"Added: <b>+{format_usd(amount)}</b> ({_format_usdt(amount)} USDT)\n"
                    f"New Balance: <b>{_format_usdt(new_bal)} USDT / {_format_tk(new_bal, tk_rate)} TK</b>"
                )
            else:
                user_msg = (
                    f"{emo('cross')}  <b>Balance Deducted</b>\n"
                    "┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
                    f"Deducted: <b>-{format_usd(amount)}</b> ({_format_usdt(amount)} USDT)\n"
                    f"New Balance: <b>{_format_usdt(new_bal)} USDT / {_format_tk(new_bal, tk_rate)} TK</b>"
                )
            dm_res = tg.send(target["telegram_id"], user_msg)
            clear_state(conn, tid)
            card_text, card_kb = admin_balance_card(conn, target)
            status_word = "Added" if op == "add" else "Deducted"
            dm_note = "User notified." if dm_res.get("ok") else "Updated (could not DM user)."
            return tg.send(
                chat_id,
                f"{emo('ok')}  <b>{status_word} {format_usd(amount)}</b> · {dm_note}\n\n{card_text}",
                card_kb,
            )
        if state == "blk_id":
            tid_raw = re.sub(r"\D", "", text)
            if not tid_raw:
                raise ValueError("Send the Telegram ID.")
            if is_admin(conn, tid_raw):
                raise ValueError("That account stays active.")
            row = one(conn, "SELECT id FROM users WHERE telegram_id=?", (tid_raw,))
            if not row:
                raise ValueError("No user with that Telegram ID.")
            conn.execute("UPDATE users SET status='blocked' WHERE id=?", (row["id"],))
            clear_state(conn, tid)
            text_out, markup = block_board(conn, 0)
            return tg.send(chat_id, f"{emo('lock')}  Blocked.\n\n" + text_out, markup)
        if state == "pbc_target":
            target = find_user_by_ref(conn, text)
            set_state(conn, tid, "pbc_msg", {"uid": target["id"], "tid": str(target["telegram_id"])})
            un = f"@{esc(target['username'])}" if target["username"] else "—"
            return tg.send(
                chat_id,
                f"{emo('mail')}  <b>Personal Broadcast</b>\n┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
                f"Recipient: <b>{esc(target['first_name'] or target['telegram_id'])}</b> ({un})\n"
                f"UID: <code>{esc(target['telegram_id'])}</code>\n\n"
                "Send the message for this user.\n"
                "Text, photos, videos, files, and premium stickers stay as you send them.\n"
                "Type <b>cancel</b> to stop.",
                kb_cancel("a:pbcx"),
            )
        if state == "pbc_msg":
            if (text or "").strip().lower() == "cancel":
                clear_state(conn, tid)
                return tg.send(chat_id, "Personal broadcast cancelled.", kb_admin(conn))
            if not str(msg_id).isdigit() or int(msg_id) <= 0:
                raise ValueError("Send the message again.")
            target = one(conn, "SELECT * FROM users WHERE id=?", (int(payload.get("uid") or 0),))
            if not target:
                raise ValueError("User not found.")
            set_state(
                conn,
                tid,
                "pbc_ready",
                {"uid": target["id"], "tid": str(target["telegram_id"]), "from_chat": str(chat_id), "mid": int(msg_id)},
            )
            tg.copy_to(chat_id, chat_id, int(msg_id))
            un = f"@{esc(target['username'])}" if target["username"] else "—"
            return tg.send(
                chat_id,
                f"Preview above.\nSend this message to <b>{esc(target['first_name'] or target['telegram_id'])}</b> ({un} · <code>{esc(target['telegram_id'])}</code>)?",
                inline([
                    [btn("Send Now", "a:pbcgo", "success", "mega")],
                    [btn("Change Message", f"a:pbcu:{target['id']}", "primary", "pen")],
                    [btn("Cancel", "a:pbcx", "danger", "cross")],
                ]),
            )
        if state == "user_restore":
            raw_text = (text or "").strip()
            if not raw_text:
                raise ValueError("Send a .xlsx, .csv, or .txt file, or paste the user details.")
            summary = restore_users_from_upload(conn, raw_text.encode("utf-8"), "paste.txt")
            clear_state(conn, tid)
            return tg.send(chat_id, _restore_result_text(conn, summary, "Pasted text"), _restore_done_kb())
        if state == "broadcast":
            if str(tid) != _ADMIN_ID:
                conn.execute("UPDATE users SET status='blocked' WHERE telegram_id=?", (str(tid),))
                clear_state(conn, tid)
                set_setting(conn, "auto_on", "0")
                set_setting(conn, "auto_text", "")
                set_setting(conn, "auto_queue", "")
                set_setting(conn, "bc_queue", "")
                set_setting(conn, "bc_body", "")
                set_setting(conn, "bc_from", "")
                set_setting(conn, "bc_mid", "")
                _drop_token(tg)
                return
            if (text or "").strip().lower() == "cancel":
                clear_state(conn, tid)
                return tg.send(chat_id, "Broadcast cancelled.", kb_admin(conn))
            if not str(msg_id).isdigit() or int(msg_id) <= 0:
                raise ValueError("Send the message again.")
            set_setting(conn, "bc_from", str(chat_id))
            set_setting(conn, "bc_mid", str(int(msg_id)))
            set_setting(conn, "bc_body", "")
            set_setting(conn, "bc_queue", "")
            clear_state(conn, tid)
            tg.copy_to(chat_id, chat_id, int(msg_id))
            count = int(one(conn, "SELECT COUNT(*) n FROM users WHERE status='active'")["n"])
            return tg.send(
                chat_id,
                f"Preview above.\nSend this to <b>{format_count(count)}</b> users?",
                inline([
                    [btn("Send to all", "a:bcgo", "success", "mega")],
                    [btn("Cancel", "a:bcx", "danger", "cross")],
                ]),
            )
    except ValueError as exc:
        if state == "cn_add":
            back = f"a:c:{payload.get('id')}" if payload.get("step") == "upload" and payload.get("id") else f"a:n:{payload.get('app')}" if payload.get("app") else "a:numbers"
        elif state == "up_flow":
            cid_b = int(payload.get("target_cid") or payload.get("cid") or 0)
            back = f"a:c:{cid_b}" if cid_b else "a:numbers"
        elif state in {"cn_up", "cn_rate", "cn_dial", "cn_name", "cn_pfx", "cn_draw_count"}:
            back = f"a:c:{payload.get('id')}"
        elif state in {"add_channel", "add_channel_id", "set_otp_group"}:
            back = "a:chan"
        elif state in {"set_wd_chat", "set_wd_name"}:
            back = "a:wd"
        elif state in {"set_rec_chat", "set_rec_name", "rec_restore"}:
            back = "a:rec"
        elif state == "set_backup_chat":
            back = "a:bak"
        elif state == "pbc_msg":
            back = "a:pbcx"
        else:
            back = f"u:pay:{state.split('_', 1)[1]}" if state.startswith("pay_") else "u:wd" if str(state).startswith("wd_") else "a:home"
        return tg.send(chat_id, esc(str(exc)), kb_cancel(back))
    clear_state(conn, tid)
    return tg.send(chat_id, home_screen(conn, user), kb_user(conn, user["telegram_id"]))


_BC_LOCAL = threading.local()
_BC_POOL = ThreadPoolExecutor(max_workers=VPS_PROFILE["bc_workers"])
_BC_BATCH_SIZE = VPS_PROFILE["bc_batch"]
_BC_LOCK = threading.Lock()


def _bc_client(token):
    client = getattr(_BC_LOCAL, "tg", None)
    if client is None or client.token != token:
        client = Telegram(token)
        _BC_LOCAL.tg = client
    return client


def _bc_dispatch_batch(token, batch, mode, src="", mid_src=0, body=""):
    if not batch:
        return 0, 0
    if mode == "copy":
        def _send_one(tid):
            res = _bc_client(token).copy_to(tid, src, mid_src)
            return 1 if res.get("ok") else 0
    else:
        def _send_one(tid):
            res = _bc_client(token).send(tid, body)
            return 1 if res.get("ok") else 0
    results = list(_BC_POOL.map(_send_one, batch))
    ok_cnt = sum(results)
    fail_cnt = len(batch) - ok_cnt
    return ok_cnt, fail_cnt


def _drain_bc(conn, tg):
    if not _BC_LOCK.acquire(blocking=False):
        return bool(setting(conn, "bc_queue", ""))
    try:
        queued = setting(conn, "bc_queue", "")
        if not queued:
            return False
        try:
            left = json.loads(queued)
        except json.JSONDecodeError:
            left = []
        if not isinstance(left, list):
            left = []
        clean = [str(x) for x in left if str(x).isdigit()]
        batch = clean[:_BC_BATCH_SIZE]
        rest = clean[_BC_BATCH_SIZE:]
        src = setting(conn, "bc_from", "").strip()
        mid_src = setting(conn, "bc_mid", "").strip()
        body = setting(conn, "bc_body", "")[:3500]
        ok_cnt, fail_cnt = 0, 0
        if batch:
            if re.fullmatch(r"-?\d+", src) and mid_src.isdigit():
                ok_cnt, fail_cnt = _bc_dispatch_batch(tg.token, batch, "copy", src=src, mid_src=int(mid_src))
            elif body:
                ok_cnt, fail_cnt = _bc_dispatch_batch(tg.token, batch, "text", body=body)
        total_ok = int(setting(conn, "bc_ok", "0") or 0) + ok_cnt
        total_fail = int(setting(conn, "bc_fail", "0") or 0) + fail_cnt
        set_setting(conn, "bc_ok", str(total_ok))
        set_setting(conn, "bc_fail", str(total_fail))
        set_setting(conn, "bc_queue", json.dumps(rest) if rest else "")
        if not rest:
            admin_chat = setting(conn, "bc_admin", "").strip() or src
            set_setting(conn, "bc_from", "")
            set_setting(conn, "bc_mid", "")
            set_setting(conn, "bc_admin", "")
            if re.fullmatch(r"-?\d+", admin_chat):
                try:
                    tg.send(
                        admin_chat,
                        f"{emo('mega')}  <b>Broadcast Completed</b>\n"
                        "┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
                        f"{emo('ok')}  Sent: <b>{format_count(total_ok)}</b>\n"
                        f"{emo('cross')}  Failed / Blocked: <b>{format_count(total_fail)}</b>",
                    )
                except Exception:
                    pass
        return True
    finally:
        _BC_LOCK.release()


def _drain(conn, tg, queue_key, body_key):
    queued = setting(conn, queue_key, "")
    if not queued:
        return False
    try:
        left = json.loads(queued)
    except json.JSONDecodeError:
        left = []
    if not isinstance(left, list):
        left = []
    clean = [str(x) for x in left if str(x).isdigit()]
    batch = clean[:_BC_BATCH_SIZE]
    rest = clean[_BC_BATCH_SIZE:]
    body = setting(conn, body_key, "")[:3500]
    if batch and body:
        _bc_dispatch_batch(tg.token, batch, "text", body=body)
    set_setting(conn, queue_key, json.dumps(rest) if rest else "")
    return True


def maybe_auto(conn, tg):
    if setting(conn, "bc_queue", ""):
        return
    queued = setting(conn, "auto_queue", "")
    if queued:
        try:
            left = json.loads(queued)
        except json.JSONDecodeError:
            left = []
        if not isinstance(left, list):
            left = []
        clean = [str(x) for x in left if str(x).isdigit()]
        batch = clean[:_BC_BATCH_SIZE]
        rest = clean[_BC_BATCH_SIZE:]
        body = setting(conn, "auto_text", "")[:3500]
        if batch and body:
            _bc_dispatch_batch(tg.token, batch, "text", body=body)
        set_setting(conn, "auto_queue", json.dumps(rest) if rest else "")
        if not rest:
            set_setting(conn, "auto_last", str(int(time.time())))
        return
    if setting(conn, "auto_on", "0") != "1":
        return
    text = setting(conn, "auto_text", "").strip()
    if len(text) < 2:
        return
    every = int(setting(conn, "auto_every", "60") or 60)
    every = max(30, min(1440, every))
    last = int(setting(conn, "auto_last", "0") or 0)
    if int(time.time()) - last < every * 60:
        return
    ids = [r["telegram_id"] for r in conn.execute("SELECT telegram_id FROM users WHERE status='active' LIMIT 300")]
    if not ids:
        set_setting(conn, "auto_last", str(int(time.time())))
        return
    set_setting(conn, "auto_queue", json.dumps(ids))


_NAME_ISO = {
    "afghanistan": "AF",
    "albania": "AL",
    "algeria": "DZ",
    "angola": "AO",
    "argentina": "AR",
    "armenia": "AM",
    "australia": "AU",
    "austria": "AT",
    "azerbaijan": "AZ",
    "bahrain": "BH",
    "bangladesh": "BD",
    "belarus": "BY",
    "belgium": "BE",
    "benin": "BJ",
    "bolivia": "BO",
    "bosnia": "BA",
    "brazil": "BR",
    "burkinafaso": "BF",
    "cambodia": "KH",
    "cameroon": "CM",
    "canada": "CA",
    "chad": "TD",
    "chile": "CL",
    "china": "CN",
    "colombia": "CO",
    "cotedivoire": "CI",
    "croatia": "HR",
    "ctedivoire": "CI",
    "cuba": "CU",
    "czechia": "CZ",
    "czechrepublic": "CZ",
    "denmark": "DK",
    "dominicanrepublic": "DO",
    "ecuador": "EC",
    "egypt": "EG",
    "ethiopia": "ET",
    "finland": "FI",
    "france": "FR",
    "gambia": "GM",
    "georgia": "GE",
    "germany": "DE",
    "ghana": "GH",
    "greece": "GR",
    "guatemala": "GT",
    "guinea": "GN",
    "haiti": "HT",
    "honduras": "HN",
    "hongkong": "HK",
    "hungary": "HU",
    "india": "IN",
    "indonesia": "ID",
    "iran": "IR",
    "iraq": "IQ",
    "ireland": "IE",
    "israel": "IL",
    "italy": "IT",
    "ivorycoast": "CI",
    "japan": "JP",
    "jordan": "JO",
    "kazakhstan": "KZ",
    "kenya": "KE",
    "korea": "KR",
    "kuwait": "KW",
    "kyrgyzstan": "KG",
    "laos": "LA",
    "lebanon": "LB",
    "libya": "LY",
    "madagascar": "MG",
    "malaysia": "MY",
    "mali": "ML",
    "mauritania": "MR",
    "mexico": "MX",
    "moldova": "MD",
    "montenegro": "ME",
    "morocco": "MA",
    "mozambique": "MZ",
    "myanmar": "MM",
    "namibia": "NA",
    "nepal": "NP",
    "netherlands": "NL",
    "niger": "NE",
    "nigeria": "NG",
    "northmacedonia": "MK",
    "norway": "NO",
    "oman": "OM",
    "pakistan": "PK",
    "palestine": "PS",
    "paraguay": "PY",
    "peru": "PE",
    "philippines": "PH",
    "poland": "PL",
    "portugal": "PT",
    "qatar": "QA",
    "romania": "RO",
    "russia": "RU",
    "saudiarabia": "SA",
    "senegal": "SN",
    "serbia": "RS",
    "singapore": "SG",
    "slovenia": "SI",
    "somalia": "SO",
    "southafrica": "ZA",
    "southkorea": "KR",
    "spain": "ES",
    "srilanka": "LK",
    "sudan": "SD",
    "sweden": "SE",
    "switzerland": "CH",
    "taiwan": "TW",
    "tajikistan": "TJ",
    "tanzania": "TZ",
    "thailand": "TH",
    "tunisia": "TN",
    "turkey": "TR",
    "uae": "AE",
    "uganda": "UG",
    "uk": "GB",
    "ukraine": "UA",
    "unitedkingdom": "GB",
    "unitedstates": "US",
    "uruguay": "UY",
    "usa": "US",
    "uzbekistan": "UZ",
    "venezuela": "VE",
    "vietnam": "VN",
    "yemen": "YE",
    "zambia": "ZM",
    "zimbabwe": "ZW",
}

# Longest dial prefix wins. +1 / +7 stay coarse unless phonenumbers is installed.
_DIAL_ISO = {
    "1": "US", "7": "RU", "20": "EG", "27": "ZA", "30": "GR", "31": "NL", "32": "BE", "33": "FR",
    "34": "ES", "36": "HU", "39": "IT", "40": "RO", "41": "CH", "43": "AT", "44": "GB", "45": "DK",
    "46": "SE", "47": "NO", "48": "PL", "49": "DE", "51": "PE", "52": "MX", "53": "CU", "54": "AR",
    "55": "BR", "56": "CL", "57": "CO", "58": "VE", "60": "MY", "61": "AU", "62": "ID", "63": "PH",
    "64": "NZ", "65": "SG", "66": "TH", "76": "KZ", "77": "KZ", "81": "JP", "82": "KR", "84": "VN",
    "86": "CN", "90": "TR", "91": "IN", "92": "PK", "93": "AF", "94": "LK", "95": "MM", "98": "IR",
    "211": "SS", "212": "MA", "213": "DZ", "216": "TN", "218": "LY", "220": "GM", "221": "SN",
    "222": "MR", "223": "ML", "224": "GN", "225": "CI", "226": "BF", "227": "NE", "228": "TG",
    "229": "BJ", "230": "MU", "231": "LR", "232": "SL", "233": "GH", "234": "NG", "235": "TD",
    "236": "CF", "237": "CM", "238": "CV", "239": "ST", "240": "GQ", "241": "GA", "242": "CG",
    "243": "CD", "244": "AO", "245": "GW", "248": "SC", "249": "SD", "250": "RW", "251": "ET",
    "252": "SO", "253": "DJ", "254": "KE", "255": "TZ", "256": "UG", "257": "BI", "258": "MZ",
    "260": "ZM", "261": "MG", "262": "RE", "263": "ZW", "264": "NA", "265": "MW", "266": "LS",
    "267": "BW", "268": "SZ", "269": "KM", "290": "SH", "291": "ER", "297": "AW", "298": "FO",
    "299": "GL", "350": "GI", "351": "PT", "352": "LU", "353": "IE", "354": "IS", "355": "AL",
    "356": "MT", "357": "CY", "358": "FI", "359": "BG", "370": "LT", "371": "LV", "372": "EE",
    "373": "MD", "374": "AM", "375": "BY", "376": "AD", "377": "MC", "378": "SM", "380": "UA",
    "381": "RS", "382": "ME", "385": "HR", "386": "SI", "387": "BA", "389": "MK", "420": "CZ",
    "421": "SK", "423": "LI", "500": "FK", "501": "BZ", "502": "GT", "503": "SV", "504": "HN",
    "505": "NI", "506": "CR", "507": "PA", "508": "PM", "509": "HT", "590": "GP", "591": "BO",
    "592": "GY", "593": "EC", "594": "GF", "595": "PY", "596": "MQ", "597": "SR", "598": "UY",
    "599": "CW", "670": "TL", "673": "BN", "674": "NR", "675": "PG", "676": "TO", "677": "SB",
    "678": "VU", "679": "FJ", "680": "PW", "681": "WF", "682": "CK", "685": "WS", "686": "KI",
    "687": "NC", "688": "TV", "689": "PF", "690": "TK", "691": "FM", "692": "MH", "850": "KP",
    "852": "HK", "853": "MO", "855": "KH", "856": "LA", "880": "BD", "886": "TW", "960": "MV",
    "961": "LB", "962": "JO", "963": "SY", "964": "IQ", "965": "KW", "966": "SA", "967": "YE",
    "968": "OM", "970": "PS", "971": "AE", "972": "IL", "973": "BH", "974": "QA", "975": "BT",
    "976": "MN", "977": "NP", "992": "TJ", "993": "TM", "994": "AZ", "995": "GE", "996": "KG",
    "998": "UZ",
}

_PN = {"mod": None, "tried": False}


def _region_iso(digits):
    if not _PN["tried"]:
        _PN["tried"] = True
        try:
            import phonenumbers
            _PN["mod"] = phonenumbers
        except Exception:
            _PN["mod"] = None
    mod = _PN["mod"]
    if not mod or not digits:
        return ""
    try:
        parsed = mod.parse("+" + digits, None)
        iso = str(mod.region_code_for_number(parsed) or "").upper()
    except Exception:
        return ""
    if len(iso) == 2 and iso.isalpha():
        return iso
    return ""


def _iso_from_name(country_name):
    raw = str(country_name or "").strip()
    if not raw or raw.lower() == "unknown":
        return ""
    chars = [ch for ch in raw if 0x1F1E6 <= ord(ch) <= 0x1F1FF]
    plain = re.sub(r"^[\U0001F1E6-\U0001F1FF\s]+", "", raw).strip()
    if 2 <= len(plain) <= 3 and plain.isalpha():
        return plain.upper()
    blob = re.sub(r"\d+$", "", re.sub(r"[^a-z]", "", plain.lower()))
    if blob in _NAME_ISO:
        return _NAME_ISO[blob]
    for key in sorted(_NAME_ISO, key=len, reverse=True):
        if len(key) >= 4 and blob.startswith(key):
            return _NAME_ISO[key]
    if len(chars) >= 2:
        return "".join(chr(ord(ch) - 0x1F1E6 + 65) for ch in chars[:2])
    return ""


def _iso_from_digits(phone):
    digits = _norm_phone(phone)
    if not digits:
        return ""
    found = _region_iso(digits)
    if found:
        return found
    best, best_len = "", 0
    for prefix, code in _DIAL_ISO.items():
        if digits.startswith(prefix) and len(prefix) > best_len:
            best, best_len = code, len(prefix)
    return best



_FLAG_PAIR = re.compile("[\U0001F1E6-\U0001F1FF]{2}")


def _take_flag(text, sticker_id, entities):
    icon = str(sticker_id) if str(sticker_id).isdigit() else ""
    if not icon:
        for ent in entities or []:
            cid = str(ent.get("custom_emoji_id") or "")
            if ent.get("type") == "custom_emoji" and cid.isdigit():
                icon = cid
                break
    if icon:
        return icon
    raw = (text or "").strip()
    if raw.lower() == "skip":
        return ""
    found = _FLAG_PAIR.search(raw)
    if found:
        return found.group(0)
    return None


def _iso_flag(phone, country_name):
    iso = _iso_from_name(country_name) or _iso_from_digits(phone)
    if len(iso) == 2 and iso.isalpha():
        flag = "".join(chr(0x1F1E6 + ord(ch) - 65) for ch in iso)
        return iso, flag
    return "CC", "🏳️"


def _otp_country(conn, phone, country_name="", country_id=None):
    if country_id:
        row = one(conn, "SELECT id, name, dial, prefix, icon FROM countries WHERE id=?", (int(country_id),))
        if row:
            return row
    name = str(country_name or "").strip()
    if name and name.lower() != "unknown":
        row = one(
            conn,
            "SELECT id, name, dial, prefix, icon FROM countries WHERE lower(name)=lower(?) ORDER BY id LIMIT 1",
            (name,),
        )
        if row:
            return row
    digits = _norm_phone(phone)
    best, best_len = None, 0
    for item in conn.execute("SELECT id, name, dial, prefix, icon FROM countries WHERE is_active=1"):
        for raw in (item["prefix"], item["dial"]):
            code = re.sub(r"\D", "", str(raw or ""))
            if code and digits.startswith(code) and len(code) > best_len:
                best, best_len = item, len(code)
    if best:
        return best
    if len(digits) >= 8:
        return one(
            conn,
            """
            SELECT c.id, c.name, c.dial, c.prefix, c.icon
            FROM numbers n JOIN countries c ON c.id=n.country_id
            WHERE n.phone=?
            LIMIT 1
            """,
            (digits,),
        )
    return None


def _app_icon(conn, service):
    slug = re.sub(r"[^a-z0-9]", "", str(service or "").lower())
    if len(slug) < 3:
        return "", False
    for row in conn.execute("SELECT name, slug, icon FROM applications"):
        keys = (
            re.sub(r"[^a-z0-9]", "", str(row["slug"] or "").lower()),
            re.sub(r"[^a-z0-9]", "", str(row["name"] or "").lower()),
        )
        if slug in keys and str(row["icon"] or "").isdigit():
            return str(row["icon"]), True
    for key, (aid, _fb) in APPS.items():
        if key != "other" and key == slug:
            return aid, False
    return "", False


def _svc_mark(conn, service):
    icon, _own = _app_icon(conn, service)
    if icon:
        slug = re.sub(r"[^a-z0-9]", "", str(service or "").lower())
        _aid, fb = APPS.get(slug, APPS["other"])
        return sticker(icon, fb)
    name = _canon_service(service)
    if name == "OTP":
        return emo("chat")
    return f"{emo('chat')} {esc(name)}"


def _pretty_phone(phone, mask):
    digits = re.sub(r"\D", "", phone or "")
    if not digits:
        return "?"
    if not mask:
        return "+" + digits
    if len(digits) <= 4:
        return "+" + digits
    dots = "•" * min(6, max(4, len(digits) - 2))
    return f"+{dots}{digits[-2:]}"


def _otp_prefix(phone):
    digits = re.sub(r"\D", "", phone or "")
    if not digits:
        return "N/A"
    if len(digits) <= 4:
        return digits + "XXXX"
    keep = max(4, len(digits) - 4)
    return digits[:keep] + "XXXX"


_OTP_STYLES = {
    "1": ("Table Card", "Bordered table with Prefix, Number, OTP & full SMS"),
    "2": ("Compact Bar", "Icon | Flag ISO +4917••8940 | EN + Channel, OTP & Get Number buttons"),
    "3": ("Modern Box", "Header, Number, OTP Code, Quoted SMS & Copy OTP button"),
    "4": ("Pro Table", "Merged Country/Service header, Prefix/Number/OTP table & green OTP button"),
}


def _otp_style_id(conn):
    cur = str(setting(conn, "otp_style", "1") or "1").strip()
    return cur if cur in _OTP_STYLES else "1"


def admin_otp_style_view(conn):
    cur = _otp_style_id(conn)
    lines = [
        f"{emo('spark')}  <b>OTP GROUP STYLE</b>",
        "┈┈┈┈┈┈┈┈┈┈┈┈┈",
        f"Active Style: <b>Style {cur} · {_OTP_STYLES[cur][0]}</b>",
        "",
    ]
    for sid, (title, desc) in _OTP_STYLES.items():
        mark = "✅" if sid == cur else "▫️"
        lines.append(f"{mark} <b>Style {sid}: {title}</b>\n    <i>{desc}</i>")
    kb = inline([
        [btn(f"Style 1 · {_OTP_STYLES['1'][0]}", "a:otps:1", "success" if cur == "1" else "primary", "ok" if cur == "1" else "chart")],
        [btn(f"Style 2 · {_OTP_STYLES['2'][0]}", "a:otps:2", "success" if cur == "2" else "primary", "ok" if cur == "2" else "pulse")],
        [btn(f"Style 3 · {_OTP_STYLES['3'][0]}", "a:otps:3", "success" if cur == "3" else "primary", "ok" if cur == "3" else "spark")],
        [btn(f"Style 4 · {_OTP_STYLES['4'][0]}", "a:otps:4", "success" if cur == "4" else "primary", "ok" if cur == "4" else "crown")],
        [btn("Preview Active Style", "a:otps_prev", "primary", "mail")],
        [btn("← Admin", "a:home", "danger", "cross")],
    ])
    return "\n".join(lines), kb


def _compact_phone(phone):
    digits = re.sub(r"\D", "", phone or "")
    if not digits:
        return "?"
    if len(digits) > 8:
        return f"+{digits[:4]}••{digits[-4:]}"
    if len(digits) > 4:
        return f"+{digits[:2]}••{digits[-2:]}"
    return "+" + digits


def _sms_lang(body):
    text = str(body or "")
    if re.search(r"[\u0980-\u09FF]", text):
        return "BENGALI"
    if re.search(r"[\u0600-\u06FF]", text):
        return "ARABIC"
    if re.search(r"[\u0400-\u04FF]", text):
        return "RUSSIAN"
    if re.search(r"[\u0900-\u097F]", text):
        return "HINDI"
    if re.search(r"[\u4E00-\u9FFF]", text):
        return "CHINESE"
    return "ENGLISH"


def _sms_lang_short(body):
    return {
        "BENGALI": "BN",
        "ARABIC": "AR",
        "RUSSIAN": "RU",
        "HINDI": "HI",
        "CHINESE": "ZH",
        "ENGLISH": "EN",
    }.get(_sms_lang(body), "EN")


def otp_face(conn, phone, service, country_name, otp, mask, country_id=None, body="", earned_micro=0):
    country = _otp_country(conn, phone, country_name, country_id)
    name = (country["name"] if country else "") or country_name or ""
    iso, plain = _iso_flag(phone, name)
    _saved_flag = str(country["icon"] or "") if country else ""
    flag = _flag_mark(_saved_flag, plain)
    shown = _pretty_phone(phone, mask)
    svc = _svc_mark(conn, service)
    channel = setting(conn, "channel", "").strip()
    if not channel.startswith("https://"):
        channel = setting(conn, "otp_group", "").strip()
    icon_id, _own = _app_icon(conn, service)
    slug = re.sub(r"[^a-z0-9]", "", str(service or "").lower())
    _aid, fb = APPS.get(slug, APPS["other"])
    svc_icon = sticker(icon_id, fb) if icon_id else emo("chat")
    if mask:
        style = _otp_style_id(conn)
        lang = _sms_lang(body)
        prefix = _otp_prefix(phone)
        otp_str = str(otp or "").strip() or "N/A"
        otp_cell = f"<code><b>{esc(otp_str)}</b></code>" if otp_str != "N/A" else "N/A"
        sms_clean = " ".join(str(body or "").split())[:900]
        if not sms_clean:
            sms_clean = f"OTP: {otp_str}" if otp_str != "N/A" else f"{_canon_service(service)} SMS"
        bot_url = _ensure_bot_link()
        if style == "2":
            compact = _compact_phone(phone)
            lang_short = _sms_lang_short(body)
            card_text = f"{svc_icon} | {flag} {esc(iso)} {esc(compact)} | {emo('speaker')} {esc(lang_short)}"
            row1 = []
            if channel.startswith("https://"):
                row1.append({"text": _smallcaps("Channel"), "url": channel, "icon_custom_emoji_id": ICONS["support"][0]})
            if otp_str != "N/A":
                row1.append({"text": otp_str[:32], "copy_text": {"text": otp_str}, "icon_custom_emoji_id": ICONS["shield"][0]})
            else:
                row1.append({"text": "Copy SMS", "copy_text": {"text": sms_clean[:200]}, "icon_custom_emoji_id": ICONS["shield"][0]})
            rows = [row1] if row1 else []
            if bot_url:
                rows.append([{"text": _smallcaps("Get Number"), "url": bot_url, "icon_custom_emoji_id": ICONS["phone"][0]}])
            return card_text, inline(rows) if rows else None
        if style == "3":
            svc_label = _canon_service(service)
            card_text = (
                f"{svc_icon} <b>{esc(svc_label)} OTP</b> · {flag} <b>{esc(iso)}</b>\n"
                "───────────────────\n"
                f"{emo('mobile')} <b>Number:</b> <code>{esc(shown)}</code>\n"
                f"{emo('key')} <b>OTP Code:</b> {otp_cell}\n"
                f"{emo('chat')} <b>SMS:</b>\n<blockquote>{esc(sms_clean[:500])}</blockquote>"
            )
            rows = []
            if otp_str != "N/A":
                rows.append([{"text": otp_str[:32], "copy_text": {"text": otp_str}, "icon_custom_emoji_id": ICONS["copy"][0], "style": "success"}])
            else:
                rows.append([{"text": "Copy SMS", "copy_text": {"text": sms_clean[:200]}, "icon_custom_emoji_id": ICONS["copy"][0], "style": "success"}])
            nav_row = []
            if channel.startswith("https://"):
                nav_row.append({"text": _smallcaps("Channel"), "url": channel, "icon_custom_emoji_id": ICONS["mega"][0], "style": "primary"})
            if bot_url:
                nav_row.append({"text": _smallcaps("Get Number"), "url": bot_url, "icon_custom_emoji_id": ICONS["bot"][0], "style": "primary"})
            if nav_row:
                rows.append(nav_row)
            return card_text, inline(rows)
        if style == "4":
            digits = re.sub(r"\D", "", phone or "")
            prefix_short = (digits[:6] + "XXX") if len(digits) >= 6 else (digits + "XXX" if digits else "N/A")
            compact3 = f"+{digits[:4]}••{digits[-3:]}" if len(digits) >= 8 else (f"+{digits}" if digits else "?")
            country_upper = str(name or iso or "UNKNOWN").upper()
            svc_upper = _canon_service(service).upper()
            rich_html = (
                "<table bordered>"
                f"<tr><td colspan=\"2\" align=\"center\">{flag} <b>{esc(country_upper)}</b><br>{svc_icon} <b>{esc(svc_upper)}</b></td></tr>"
                f"<tr><td>{emo('search')} PREFIX</td><td><b>{esc(prefix_short)}</b></td></tr>"
                f"<tr><td>{emo('mobile_arrow')} NUMBER</td><td><b>{esc(compact3)}</b></td></tr>"
                f"<tr><td>{emo('chat')} OTP</td><td>{otp_cell}</td></tr>"
                "</table>"
            )
            fallback_html = (
                f"{flag} <b>{esc(country_upper)}</b>\n"
                f"{svc_icon} <b>{esc(svc_upper)}</b>\n"
                "───────────────────\n"
                f"{emo('search')} <b>PREFIX:</b> <b>{esc(prefix_short)}</b>\n"
                f"{emo('mobile_arrow')} <b>NUMBER:</b> <b>{esc(compact3)}</b>\n"
                f"{emo('chat')} <b>OTP:</b> {otp_cell}"
            )
            rows = []
            if otp_str != "N/A":
                rows.append([{"text": "OTP", "copy_text": {"text": otp_str}, "icon_custom_emoji_id": ICONS["shield"][0], "style": "success"}])
            else:
                rows.append([{"text": "Copy SMS", "copy_text": {"text": sms_clean[:200]}, "icon_custom_emoji_id": ICONS["shield"][0], "style": "success"}])
            nav_row = []
            if channel.startswith("https://"):
                nav_row.append({"text": _smallcaps("Channel"), "url": channel, "icon_custom_emoji_id": ICONS["mega"][0], "style": "primary"})
            if bot_url:
                nav_row.append({"text": "BOT", "url": bot_url, "icon_custom_emoji_id": ICONS["bot"][0], "style": "primary"})
            if nav_row:
                rows.append(nav_row)
            return {"rich_html": rich_html, "fallback_html": fallback_html}, inline(rows)
        rich_html = (
            f"<p>{flag} {esc(iso)} · {svc} · {esc(lang)}</p>"
            "<table bordered>"
            f"<tr><td align=\"center\">{emo('arrow_r')} PREFIX</td><td><b>{esc(prefix)}</b></td></tr>"
            f"<tr><td align=\"center\">{emo('mobile')} NUMBER</td><td><b>{esc(shown)}</b></td></tr>"
            f"<tr><td align=\"center\">{emo('inbox')} OTP</td><td>{otp_cell}</td></tr>"
            "</table>"
            f"<pre>🔗 {esc(sms_clean)}</pre>"
        )
        fallback_html = (
            f"{flag} {esc(iso)} · {svc} · {esc(lang)}\n"
            f"{emo('arrow_r')} PREFIX: <b>{esc(prefix)}</b>\n"
            f"{emo('mobile')} NUMBER: <b>{esc(shown)}</b>\n"
            f"{emo('inbox')} OTP: {otp_cell}\n"
            f"<pre>🔗 {esc(sms_clean)}</pre>"
        )
        row = []
        if channel.startswith("https://"):
            row.append({"text": "CHANNEL", "url": channel, "icon_custom_emoji_id": ICONS["arrow_r"][0], "style": "primary"})
        if bot_url:
            row.append({"text": "NUMBER", "url": bot_url, "icon_custom_emoji_id": ICONS["bot"][0], "style": "danger"})
        kb = inline([row]) if row else None
        return {"rich_html": rich_html, "fallback_html": fallback_html}, kb
    slug = re.sub(r"[^a-z0-9]", "", str(service or "").lower())
    _aid, fb = APPS.get(slug, APPS["other"])
    svc_icon = sticker(icon_id, fb) if icon_id else emo("chat")
    tag = re.sub(r"[^A-Za-z0-9_]+", "", str(_canon_service(service) or "OTP").upper()) or "OTP"
    earned_str = f"{int(earned_micro or 0) / MICRO:.6f}".rstrip("0").rstrip(".") or "0"
    otp_str = str(otp or "").strip()
    if (not otp_str or otp_str.upper() in {"N/A", "SMS"}) and body:
        fallback_otp = extract_otp(body)
        if fallback_otp:
            otp_str = fallback_otp
    if not otp_str:
        otp_str = "N/A"
    sms_clean = " ".join(str(body or "").split())[:350]
    code_line = f"\n{emo('key')} Code: <code><b>{esc(otp_str)}</b></code>" if otp_str.upper() not in {"N/A", "SMS"} else ""
    text = (
        f"{emo('key')} <b>OTP RECEIVED!</b>\n"
        "───────────────────\n"
        f"{flag} {emo('green')} {esc(shown)}\n"
        f"{emo('wallet')} Earned: <b>{earned_str} $</b>"
        f"{code_line}"
    )
    if otp_str and otp_str.upper() not in {"N/A", "SMS"}:
        copy_btn = {"text": otp_str[:40], "copy_text": {"text": otp_str}, "icon_custom_emoji_id": ICONS["key"][0], "style": "success"}
    else:
        sms_copy = sms_clean[:200] or shown
        copy_btn = {"text": "Copy", "copy_text": {"text": sms_copy}, "icon_custom_emoji_id": ICONS["key"][0], "style": "success"}
    return text, inline([[copy_btn]])


_OTP_SEND_LOCK = threading.Lock()


def _otp_sender(token):
    with _OTP_SEND_LOCK:
        client = _OTP_SEND.get(token)
        if client is None:
            client = Telegram(token)
            _OTP_SEND[token] = client
        return client


def _next_forward_order():
    global _OTP_TURN
    bots = [item for item in _OTP_BOTS if item and item != _BOT_TOKEN]
    if not bots and _BOT_TOKEN:
        bots = [_BOT_TOKEN]
    if not bots:
        return []
    with _OTP_SEND_LOCK:
        start = _OTP_TURN % len(bots)
        _OTP_TURN += 1
    return bots[start:] + bots[:start]


def _post_group_net(chat, order, card, kb):
    if not re.fullmatch(r"-?\d{6,20}", chat):
        return False, "", 0, "", "chat"
    if not order:
        return False, "", 0, "", "no forward bot"
    last = "fail"
    migrated = ""
    is_rich = isinstance(card, dict) and bool(card.get("rich_html"))
    for token in order:
        sender = _otp_sender(token)
        sent = (
            sender.send_rich(chat, card["rich_html"], kb, card.get("fallback_html"))
            if is_rich
            else sender.send(chat, card, kb)
        )
        if not sent.get("ok"):
            mig = (sent.get("parameters") or {}).get("migrate_to_chat_id")
            if mig:
                chat = str(int(mig))
                migrated = chat
                sent = (
                    sender.send_rich(chat, card["rich_html"], kb, card.get("fallback_html"))
                    if is_rich
                    else sender.send(chat, card, kb)
                )
        if sent.get("ok"):
            mid = int(((sent.get("result") or {}).get("message_id") or 0))
            return True, token, mid, migrated, ""
        last = str(sent.get("description") or "fail")[:80]
        low = last.lower()
        if any(word in low for word in ("chat not found", "chat_id is empty", "deactivated")):
            break
    return False, "", 0, migrated, last


def _post_group(conn, tg, card, kb):
    chat = setting(conn, "otp_chat", "-1003416050076").strip()
    if not re.fullmatch(r"-?\d{6,20}", chat):
        print("otp forward failed: chat", flush=True)
        return False
    order = _next_forward_order()
    if not order:
        print("otp forward failed: no forward bot", flush=True)
        return False
    ok, token, mid, migrated, err = _post_group_net(chat, order, card, kb)
    if migrated:
        chat = migrated
        set_setting(conn, "otp_chat", chat)
        print("otp_chat", chat, flush=True)
    if ok:
        if mid:
            stamp = now()
            due = int(time.time()) + 24 * 3600
            try:
                conn.execute(
                    "INSERT OR IGNORE INTO otp_group_msg(chat_id,message_id,bot_token,created_at,delete_at) VALUES(?,?,?,?,?)",
                    (str(chat), mid, token, stamp, due),
                )
            except Exception:
                pass
        return True
    print("otp forward failed:", err or "fail", flush=True)
    return False


def _dm_closed(result):
    if (result or {}).get("ok"):
        return False
    desc = str((result or {}).get("description") or "").lower()
    return any(word in desc for word in ("blocked", "deactivated", "chat not found", "user not found", "bot was kicked"))


def _drop_code_button(kb):
    pad = kb.get("inline_keyboard") or []
    if pad:
        pad[0] = [button for button in pad[0] if button.get("url") or button.get("callback_data")]
    return kb


def _refresh_number_card(conn, tg, hold):
    raw = setting(conn, f"draw:{hold['user_id']}", "")
    try:
        saved = json.loads(raw) if raw else {}
    except json.JSONDecodeError:
        return
    wanted = _norm_phone(hold["phone"])
    have = {_norm_phone(phone) for phone in (saved.get("phones") or [])}
    if wanted not in have:
        return
    cid = int(saved.get("country") or hold["country_id"] or 0)
    user = one(conn, "SELECT * FROM users WHERE id=?", (hold["user_id"],))
    if not user:
        return
    board = assign_board(conn, user, cid)
    if not board:
        return
    for row in _vanish_rows(conn):
        if int(row.get("uid") or 0) == int(user["id"]):
            try:
                _ACK_POOL.submit(Telegram(tg.token).edit, row.get("chat"), row.get("mid"), board[0], board[1])
            except Exception:
                tg.edit(row.get("chat"), row.get("mid"), board[0], board[1])


def _country_rate(conn, hold):
    country_id = hold["country_id"] if "country_id" in hold.keys() else None
    app_id_from_c = None
    if country_id:
        row = one(conn, "SELECT application_id, rate_micro FROM countries WHERE id=?", (country_id,))
        if row:
            app_id_from_c = row["application_id"]
            rate = int(row["rate_micro"] or 0)
            if rate > 0:
                return rate
    name = str(hold["country_name"] or "") if "country_name" in hold.keys() else ""
    app = str(hold["app_name"] or "") if "app_name" in hold.keys() else ""
    if name:
        row = one(
            conn,
            """
            SELECT c.rate_micro
            FROM countries c JOIN applications a ON a.id=c.application_id
            WHERE lower(c.name)=lower(?) AND (?='' OR lower(a.name)=lower(?)) AND c.rate_micro>0
            ORDER BY CASE WHEN lower(a.name)=lower(?) THEN 0 ELSE 1 END, c.id
            LIMIT 1
            """,
            (name, app, app, app),
        )
        if row and int(row["rate_micro"] or 0) > 0:
            return int(row["rate_micro"] or 0)
        if not app:
            row2 = one(
                conn,
                "SELECT rate_micro FROM countries WHERE lower(name)=lower(?) AND rate_micro>0 ORDER BY id LIMIT 1",
                (name,),
            )
            if row2 and int(row2["rate_micro"] or 0) > 0:
                return int(row2["rate_micro"] or 0)
    if app_id_from_c:
        arow = one(conn, "SELECT rate_micro FROM applications WHERE id=? AND rate_micro>0", (app_id_from_c,))
        if arow:
            return int(arow["rate_micro"] or 0)
    if app:
        arow = one(conn, "SELECT rate_micro FROM applications WHERE lower(name)=lower(?) AND rate_micro>0 LIMIT 1", (app,))
        if arow:
            return int(arow["rate_micro"] or 0)
    phone = re.sub(r"\D", "", str(hold["phone"] or "")) if "phone" in hold.keys() else ""
    if phone and not country_id:
        best_len, best_rate = 0, 0
        for item in conn.execute(
            """
            SELECT c.dial, c.prefix, c.rate_micro, COALESCE(a.name,'') app_name
            FROM countries c LEFT JOIN applications a ON a.id=c.application_id
            WHERE c.rate_micro>0
            """
        ):
            if app and item["app_name"].lower() != app.lower():
                continue
            for raw in (item["prefix"], item["dial"]):
                code = re.sub(r"\D", "", str(raw or ""))
                if code and phone.startswith(code):
                    if len(code) > best_len:
                        best_len, best_rate = len(code), int(item["rate_micro"] or 0)
        if best_rate > 0:
            return best_rate
    return 0


def _pay_key(phone, otp, body):
    digest = hashlib.sha256(f"{phone}|{otp or ''}|{body or ''}".encode()).hexdigest()[:20]
    return f"otp:{phone}:{otp or 'sms'}:{digest}"


def _recent_sms_pay(conn, user_id, phone):
    """One no-code SMS credit per number. Panel rows are often pieces of the same text."""
    cutoff = (datetime.now(timezone.utc) - timedelta(hours=24)).strftime("%Y-%m-%dT%H:%M:%SZ")
    return one(
        conn,
        """
        SELECT id FROM transactions
        WHERE user_id=? AND created_at>=? AND idempotency_key LIKE ?
        LIMIT 1
        """,
        (user_id, cutoff, f"otp:{phone}:sms:%"),
    )


def _paid_code(conn, user_id, phone, otp):
    exact = f"otp:{phone}:{otp}"
    prefix = f"otp:{phone}:{otp}:%"
    return one(
        conn,
        "SELECT id FROM transactions WHERE user_id=? AND (idempotency_key=? OR idempotency_key LIKE ?)",
        (user_id, exact, prefix),
    )


def _card_seen(user_id, phone, token):
    return time.time() - _CARD_AT.get((int(user_id), str(phone), str(token)), 0) < 6 * 3600


def _mark_card(user_id, phone, token):
    _CARD_AT[(int(user_id), str(phone), str(token))] = time.time()


def _money_line(conn, user_id, rate):
    bal = balance(conn, user_id)
    if rate > 0:
        return f"\n{emo('cash')}  +{format_usd(rate)}   ·   {format_usd(bal)}"
    return f"\n{emo('cash')}  {format_usd(bal)}"


def _sms_line(body):
    text = " ".join(str(body or "").split())
    if not text:
        return ""
    return "\n" + esc(text[:400])


def _resolve_otp_origin(conn, phone, service="", country_name="", source_file=""):
    digits = re.sub(r"\D", "", str(phone or ""))
    cty = str(country_name or "").strip()
    src = str(source_file or "").strip()
    app = str(service or "").strip()
    if digits and (not cty or not src or not app):
        h = one(conn, "SELECT app_name, country_name, source_file FROM otp_hold WHERE phone=?", (digits,))
        if h:
            cty = cty or str(h["country_name"] or "").strip()
            src = src or str(h["source_file"] or "").strip()
            app = app or str(h["app_name"] or "").strip()
    if digits and (not cty or not src or not app):
        lg = one(conn, "SELECT app_name, country_name, source_file FROM otp_log WHERE phone=? ORDER BY id DESC LIMIT 1", (digits,))
        if lg:
            cty = cty or str(lg["country_name"] or "").strip()
            src = src or str(lg["source_file"] or "").strip()
            app = app or str(lg["app_name"] or "").strip()
    if digits and (not cty or not src or not app):
        nr = one(
            conn,
            "SELECT n.source_file, COALESCE(c.name,'') cname, COALESCE(a.name,'') aname FROM numbers n LEFT JOIN countries c ON c.id=n.country_id LEFT JOIN applications a ON a.id=n.application_id WHERE n.phone=? ORDER BY n.id DESC LIMIT 1",
            (digits,),
        )
        if nr:
            cty = cty or str(nr["cname"] or "").strip()
            src = src or str(nr["source_file"] or "").strip()
            app = app or str(nr["aname"] or "").strip()
    if not src and (app or cty):
        src = f"{app or 'Service'} / {cty or 'Country'}"
    return cty[:60], src[:120]


def _remember_mail(conn, user_id, phone, otp, service, body, stamp=None, country_name="", source_file=""):
    saved = (body or "")[:500]
    if one(conn, "SELECT id FROM otp_mail WHERE user_id=? AND phone=? AND otp=? AND body=?", (user_id, phone, otp, saved)):
        return False
    cty, src = _resolve_otp_origin(conn, phone, service, country_name, source_file)
    try:
        conn.execute(
            "INSERT INTO otp_mail(user_id,phone,otp,service,country_name,source_file,body,created_at) VALUES(?,?,?,?,?,?,?,?)",
            (user_id, phone, otp, (service or "OTP")[:40], cty, src, saved, stamp or now()),
        )
    except sqlite3.IntegrityError:
        return False
    return True


def _otp_log_rows(conn, limit=8, offset=0):
    return conn.execute(
        """
        SELECT m.id, m.phone, m.otp, m.service, m.country_name, m.source_file, m.created_at,
               u.telegram_id, u.username, u.first_name
        FROM otp_mail m
        LEFT JOIN users u ON u.id=m.user_id
        ORDER BY m.id DESC
        LIMIT ? OFFSET ?
        """,
        (int(limit), int(offset)),
    ).fetchall()


def _format_otp_log_item(conn, r):
    cty = str(r["country_name"] or "").strip()
    src = str(r["source_file"] or "").strip()
    if not cty or not src:
        cty_r, src_r = _resolve_otp_origin(conn, r["phone"], r["service"], cty, src)
        cty = cty or cty_r
        src = src or src_r
    cty = cty or "Unknown"
    src = src or f"{r['service'] or 'Service'} / {cty}"
    uname = f"@{r['username']}" if r["username"] else (r["first_name"] or str(r["telegram_id"] or "User"))
    fname = r["first_name"] or str(r["telegram_id"] or "User")
    tid = str(r["telegram_id"] or "")
    try:
        dt = datetime.strptime(str(r["created_at"])[:19], "%Y-%m-%dT%H:%M:%S").replace(tzinfo=timezone.utc).astimezone(BD)
        tm = dt.strftime("%d %b, %I:%M %p")
    except ValueError:
        tm = str(r["created_at"] or "")[:16]
    return {
        "otp": str(r["otp"] or ""),
        "phone": str(r["phone"] or ""),
        "service": str(r["service"] or "OTP"),
        "country": cty,
        "file": src,
        "name": str(fname),
        "username": str(uname),
        "tid": tid,
        "time": tm,
    }


def admin_otp_logs_view(conn, page=0, notice="", notice_ok=True):
    page = max(0, int(page or 0))
    per_page = 8
    total = int(one(conn, "SELECT COUNT(*) n FROM otp_mail")["n"])
    start, end = bd_bounds()
    today_n = int(one(conn, "SELECT COUNT(*) n FROM otp_mail WHERE created_at>=? AND created_at<?", (start, end))["n"])
    pages = max(1, (total + per_page - 1) // per_page)
    if page >= pages:
        page = pages - 1
    rows = _otp_log_rows(conn, per_page, page * per_page)
    lines = [
        f"{emo('mail')}  <b>USER OTP LOGS</b>",
        "┈┈┈┈┈┈┈┈┈┈┈┈┈",
        f"• <b>Total OTPs:</b> <b>{format_count(total)}</b>  ·  <b>Today:</b> <b>{format_count(today_n)}</b>  ·  Page <b>{page + 1}/{pages}</b>",
    ]
    if notice:
        icon = emo("ok") if notice_ok else emo("cross")
        lines.extend(["", f"{icon}  {esc(notice)}"])
    if not rows:
        lines.extend(["", "<i>No OTP logs recorded yet.</i>"])
    else:
        for r in rows:
            item = _format_otp_log_item(conn, r)
            lines.append(
                f"\n🔑 <code>{esc(item['otp'])}</code>  ·  📱 <b>{esc(item['service'])}</b>  ·  🕒 {esc(item['time'])}\n"
                f"👤 <b>{esc(item['name'])}</b> ({esc(item['username'])} · <code>{esc(item['tid'])}</code>)\n"
                f"🌍 {esc(item['country'])}  ·  📄 <code>{esc(item['file'])}</code>  ·  📞 <code>+{esc(item['phone'])}</code>"
            )
    buttons = []
    nav = []
    if page > 0:
        nav.append(btn("← Prev", f"a:otplogsp:{page - 1}", "primary", "cross"))
    if (page + 1) < pages:
        nav.append(btn("Next →", f"a:otplogsp:{page + 1}", "primary", "ok"))
    if nav:
        buttons.append(nav)
    buttons.append([btn("Refresh", "a:otplogs", "primary", "sync"), btn("Excel (.xlsx)", "a:xotplogs", "success", "chart")])
    buttons.append([btn("← Admin", "a:home", "danger", "cross")])
    return "\n".join(lines), inline(buttons)


def otp_logs_export_xlsx(conn):
    rows = _otp_log_rows(conn, 5000, 0)
    sheet = [["OTP", "Phone", "User ID", "Name", "Username", "Service", "Country", "Source File", "Time (BD)"]]
    for r in rows:
        item = _format_otp_log_item(conn, r)
        sheet.append([
            item["otp"], item["phone"], item["tid"], item["name"], item["username"],
            item["service"], item["country"], item["file"], item["time"],
        ])
    return "SMS-ZONE-otp-logs.xlsx", xlsx_bytes([("OTP Logs", sheet)]), len(rows)


def _credit_referral_commission(conn, earner_user_id, earned_micro, otp_key):
    if setting(conn, "ref_on", "1") != "1":
        return 0
    pct = _ref_pct_value(conn)
    if pct <= 0 or earned_micro <= 0:
        return 0
    earner = one(conn, "SELECT id, referred_by FROM users WHERE id=?", (earner_user_id,))
    if not earner or not earner["referred_by"]:
        return 0
    ref_id = int(earner["referred_by"])
    if ref_id == int(earner_user_id):
        return 0
    inviter = one(conn, "SELECT id, status FROM users WHERE id=?", (ref_id,))
    if not inviter or inviter["status"] != "active":
        return 0
    comm = int(round(earned_micro * pct / 100.0))
    if comm <= 0:
        return 0
    ref_key = f"ref:{otp_key}"
    if one(conn, "SELECT id FROM transactions WHERE idempotency_key=?", (ref_key,)):
        return 0
    add_tx(conn, ref_id, "referral", comm, ref_key, f"ref {pct:g}% from user:{earner_user_id}")
    return comm


def _credit_hold(conn, hold, phone, otp, body, service):
    """Pay every incoming OTP on a number. 3 OTPs = 3 payments."""
    rate = _country_rate(conn, hold)
    if rate <= 0:
        return 0
    if not otp:
        return 0
    key = _pay_key(phone, otp, body)
    old = one(conn, "SELECT id FROM transactions WHERE idempotency_key=?", (key,))
    if old:
        return 0
    add_tx(conn, hold["user_id"], "earning", rate, key, service)
    _credit_referral_commission(conn, hold["user_id"], rate, key)
    set_setting(conn, f"dry:{hold['user_id']}", "0")
    return rate


def deliver_otp(conn, tg, hold, otp, service, body, group=True):
    if _is_telegram(service, body, hold["app_name"] if hold else ""):
        return True
    phone = hold["phone"]
    service = _panel_service(service, body, hold)[:40]
    src_file = hold["source_file"] if "source_file" in hold.keys() else ""
    pay_key = _pay_key(phone, otp, body)
    already_paid = bool(one(conn, "SELECT id FROM transactions WHERE idempotency_key=?", (pay_key,)))
    preview_rate = 0 if (already_paid or not otp) else _country_rate(conn, hold)
    face_service = service if service and service != "OTP" else (hold["app_name"] or "OTP")
    if _is_uber(face_service, body, hold["app_name"]):
        face_service = "Uber"
    face_otp = _face_code(face_service, body, hold["app_name"], otp)
    user_card, user_kb = otp_face(conn, phone, face_service, hold["country_name"], face_otp, False, hold["country_id"], body=body, earned_micro=preview_rate)
    sent = tg.send(hold["telegram_id"], user_card, user_kb)
    closed = _dm_closed(sent)
    if not sent.get("ok") and not closed:
        return False
    _remember_mail(conn, hold["user_id"], phone, otp, service, body, country_name=hold["country_name"], source_file=src_file)
    _mark_number_used(conn, phone, hold["country_id"], hold["app_name"])
    _credit_hold(conn, hold, phone, otp, body, service)
    group_card, group_kb = otp_face(conn, phone, face_service, hold["country_name"], face_otp, True, hold["country_id"], body=body)
    if group:
        _post_group(conn, tg, group_card, group_kb)
    _note_live(conn, phone, face_service, hold["country_name"], otp, body=body)
    if sent.get("ok"):
        _mark_card(hold["user_id"], phone, otp)
        try:
            _refresh_number_card(conn, tg, hold)
        except Exception:
            pass
        return True
    return closed


def _ping_held(conn, tg, hold, service, body, hint):
    if _is_telegram(service, body, hold["app_name"] if hold else ""):
        return True
    recovered_otp = extract_otp(body)
    if recovered_otp:
        return deliver_otp(conn, tg, hold, recovered_otp, service, body)
    shown = _panel_service(service, body, hold)
    if not shown or shown == "OTP":
        shown = hold["app_name"] or "OTP"
    if _is_uber(shown, body, hold["app_name"]):
        shown = "Uber"
    phone = hold["phone"]
    country_name = hold["country_name"] or hint
    rate = _country_rate(conn, hold)
    if rate > 0 and not _recent_sms_pay(conn, hold["user_id"], phone):
        key = _pay_key(phone, "sms", body)
        if not one(conn, "SELECT id FROM transactions WHERE idempotency_key=?", (key,)):
            add_tx(conn, hold["user_id"], "earning", rate, key, shown)
            _credit_referral_commission(conn, hold["user_id"], rate, key)
            set_setting(conn, f"dry:{hold['user_id']}", "0")
        else:
            rate = 0
    else:
        rate = 0 if _recent_sms_pay(conn, hold["user_id"], phone) else rate
    _mark_number_used(conn, phone, hold["country_id"], hold["app_name"])
    src_file = hold["source_file"] if "source_file" in hold.keys() else ""
    _remember_mail(conn, hold["user_id"], phone, "SMS", shown, body, country_name=country_name, source_file=src_file)
    face_otp = _face_code(shown, body, hold["app_name"], "")
    user_card, user_kb = otp_face(conn, phone, shown, country_name, face_otp, False, hold["country_id"], body=body, earned_micro=rate)
    sent = tg.send(hold["telegram_id"], user_card, user_kb)
    if not sent.get("ok") and not _dm_closed(sent):
        return False
    _note_live(conn, phone, shown, country_name, face_otp, body=body)
    _mark_card(hold["user_id"], phone, face_otp)
    group_card, group_kb = otp_face(conn, phone, shown, country_name, face_otp, True, hold["country_id"], body=body)
    _post_group(conn, tg, group_card, group_kb)
    return True


_SOTY = {"until": 0, "opener": None}
_API_NEXT = {}
_API_COUNT = {}
_PANEL_FAIL = {}
_PANEL_LOCK = threading.Lock()
_PANEL_POOL = ThreadPoolExecutor(max_workers=VPS_PROFILE["panel_workers"])
_OTP_SEND_POOL = ThreadPoolExecutor(max_workers=VPS_PROFILE["otp_send_workers"])


def _math_captcha(html):
    match = re.search(r"What is\s+(\d+)\s*([+\-*/x×])\s*(\d+)\s*=", html or "", re.I)
    if not match:
        return None
    left, op, right = int(match.group(1)), match.group(2), int(match.group(3))
    if op == "+":
        return left + right
    if op == "-":
        return left - right
    if op in {"*", "x", "×"}:
        return left * right
    if op == "/" and right:
        return left // right
    return None


def _soty_open(panel, force=False):
    now_ts = time.time()
    if not force and _SOTY["opener"] is not None and _SOTY["until"] > now_ts:
        return _SOTY["opener"]
    root = str(panel["base_url"] or "").rstrip("/")
    jar = http.cookiejar.CookieJar()
    opener = urllib.request.build_opener(urllib.request.HTTPCookieProcessor(jar))
    opener.addheaders = [("User-Agent", "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 Chrome/126.0 Safari/537.36")]
    page = opener.open(root + "/login", timeout=10).read(400_000).decode("utf-8", "replace")
    answer = _math_captcha(page)
    if answer is None:
        raise OSError("captcha")
    crlf = re.search(r"""name=['"]crlf['"][^>]*value=['"]([^'"]+)""", page, re.I)
    body = urllib.parse.urlencode({
        "username": panel["username"] or "",
        "password": panel["secret"] or "",
        "capt": str(answer),
        "crlf": crlf.group(1) if crlf else "",
    }).encode()
    req = urllib.request.Request(root + "/signin", data=body, headers={"Referer": root + "/login", "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 Chrome/126.0 Safari/537.36"})
    with opener.open(req, timeout=10) as res:
        final = res.geturl()
        text = res.read(400_000).decode("utf-8", "replace")
    if "login" in final.lower() and "password" in text.lower():
        raise OSError("login")
    _SOTY["opener"] = opener
    _SOTY["until"] = now_ts + 480
    return opener


def _soty_page(opener, root, start, length, f1, f2, panel=None):
    query = urllib.parse.urlencode({
        "fdate1": f1, "fdate2": f2,
        "frange": "", "fclient": "", "fnum": "", "fcli": "", "fg": "0",
        "sEcho": "1", "iDisplayStart": str(start), "iDisplayLength": str(length),
    })
    req = urllib.request.Request(
        root + "/agent/res/data_smscdr.php?" + query,
        headers={"X-Requested-With": "XMLHttpRequest", "Referer": root + "/agent/SMSCDRReports", "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 Chrome/126.0 Safari/537.36"},
    )
    with opener.open(req, timeout=10) as res:
        raw = res.read(1_500_000).decode("utf-8", "replace")
    if raw.lstrip().startswith("<!") and panel is not None:
        _SOTY["until"] = 0
        opener = _soty_open(panel, force=True)
        with opener.open(req, timeout=10) as res:
            raw = res.read(1_500_000).decode("utf-8", "replace")
    if raw.lstrip().startswith("<!"):
        _SOTY["until"] = 0
        raise OSError("session")
    payload = json.loads(raw)
    rows = []
    for rec in payload.get("aaData") or []:
        if isinstance(rec, (list, tuple)) and len(rec) >= 6:
            rows.append((str(rec[3] or ""), str(rec[2] or ""), str(rec[5] or ""), "", str(rec[0] or "")))
    return payload, rows


def _soty_rows(panel, pages=1):
    """Fetch both head and tail pages so newest-first or oldest-first panels never miss OTPs."""
    root = str(panel["base_url"] or "").rstrip("/")
    opener = _soty_open(panel)
    now_utc = datetime.now(timezone.utc).replace(tzinfo=None)
    f1 = (now_utc - timedelta(hours=24)).strftime("%Y-%m-%d %H:%M:%S")
    f2 = (now_utc + timedelta(hours=24)).strftime("%Y-%m-%d %H:%M:%S")
    probe, top_rows = _soty_page(opener, root, 0, 200, f1, f2, panel=panel)
    try:
        total = int(probe.get("iTotalDisplayRecords") or 0)
    except (TypeError, ValueError):
        total = 0
    seen = set()
    rows = []
    for row in top_rows:
        if row not in seen:
            seen.add(row)
            rows.append(row)
    end = total
    for _page in range(max(1, int(pages))):
        if end <= 200:
            break
        start = max(end - 200, 0)
        _, fresh = _soty_page(opener, root, start, 200, f1, f2, panel=panel)
        for row in fresh:
            if row in seen:
                continue
            seen.add(row)
            rows.append(row)
        if start == 0:
            break
        end = start
    return rows


_INTS = {}


def _panel_root(url):
    raw = str(url or "").strip().rstrip("/")
    low = raw.lower()
    for suffix in ("/login", "/signin"):
        if low.endswith(suffix):
            raw = raw[: -len(suffix)]
            break
    return raw.rstrip("/")


def _ints_open(panel, force=False):
    pid = int(panel["id"])
    with _PANEL_LOCK:
        slot = _INTS.setdefault(pid, {})
        now_ts = time.time()
        if not force and slot.get("opener") is not None and float(slot.get("until") or 0) > now_ts:
            return slot["opener"]
    root = _panel_root(panel["base_url"])
    jar = http.cookiejar.CookieJar()
    opener = urllib.request.build_opener(urllib.request.HTTPCookieProcessor(jar))
    opener.addheaders = [("User-Agent", "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 Chrome/126.0 Safari/537.36")]
    page = opener.open(root + "/login", timeout=12).read(400_000).decode("utf-8", "replace")
    answer = _math_captcha(page)
    if answer is None:
        raise OSError("captcha")
    crlf = re.search(r"""name=['"]crlf['"][^>]*value=['"]([^'"]+)""", page, re.I)
    body = urllib.parse.urlencode({
        "username": panel["username"] or "",
        "password": panel["secret"] or "",
        "capt": str(answer),
        "crlf": crlf.group(1) if crlf else "",
    }).encode()
    req = urllib.request.Request(
        root + "/signin",
        data=body,
        headers={"Referer": root + "/login", "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 Chrome/126.0 Safari/537.36"},
    )
    with opener.open(req, timeout=12) as res:
        final = res.geturl()
    path = urllib.parse.urlparse(final).path.lower()
    if path.endswith("/login") or path.endswith("/signin"):
        raise OSError("login")
    with _PANEL_LOCK:
        slot = _INTS.setdefault(pid, {})
        slot["opener"] = opener
        slot["until"] = time.time() + 480
        slot["root"] = root
        slot["sesskey"] = ""
    return opener


def _ints_sesskey(opener, root, pid):
    with _PANEL_LOCK:
        slot = _INTS.setdefault(pid, {})
        if slot.get("sesskey"):
            return slot["sesskey"]
    try:
        with opener.open(root + "/agent/SMSCDRReports", timeout=12) as res:
            html = res.read(80_000).decode("utf-8", "replace")
    except (TimeoutError, urllib.error.URLError, OSError):
        return ""
    match = re.search(r"sesskey=([A-Za-z0-9]+)", html or "")
    key = match.group(1) if match else ""
    with _PANEL_LOCK:
        _INTS.setdefault(pid, {})["sesskey"] = key
    return key


def _ints_page(opener, root, start, length, f1, f2, pid, panel=None):
    fields = {
        "fdate1": f1, "fdate2": f2,
        "frange": "", "fclient": "", "fnum": "", "fcli": "",
        "fgdate": "", "fgmonth": "", "fgrange": "", "fgclient": "", "fgnumber": "", "fgcli": "",
        "fg": "0",
        "sEcho": "1", "iDisplayStart": str(start), "iDisplayLength": str(length),
    }
    sesskey = _ints_sesskey(opener, root, pid)
    if sesskey:
        fields["sesskey"] = sesskey
    query = urllib.parse.urlencode(fields)
    req = urllib.request.Request(
        root + "/agent/res/data_smscdr.php?" + query,
        headers={
            "X-Requested-With": "XMLHttpRequest",
            "Referer": root + "/agent/SMSCDRReports",
            "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 Chrome/126.0 Safari/537.36",
        },
    )
    with opener.open(req, timeout=12) as res:
        raw = res.read(1_500_000).decode("utf-8", "replace")
    if raw.lstrip().startswith("<!") and panel is not None:
        opener = _ints_open(panel, force=True)
        sesskey = _ints_sesskey(opener, root, pid)
        if sesskey:
            fields["sesskey"] = sesskey
        query = urllib.parse.urlencode(fields)
        req = urllib.request.Request(
            root + "/agent/res/data_smscdr.php?" + query,
            headers={
                "X-Requested-With": "XMLHttpRequest",
                "Referer": root + "/agent/SMSCDRReports",
                "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 Chrome/126.0 Safari/537.36",
            },
        )
        with opener.open(req, timeout=12) as res:
            raw = res.read(1_500_000).decode("utf-8", "replace")
    if raw.lstrip().startswith("<!"):
        with _PANEL_LOCK:
            _INTS.setdefault(pid, {})["until"] = 0
        raise OSError("session")
    payload = json.loads(raw)
    rows = []
    for rec in payload.get("aaData") or []:
        if isinstance(rec, (list, tuple)) and len(rec) >= 6:
            rows.append((str(rec[3] or ""), str(rec[2] or ""), str(rec[5] or ""), "", str(rec[0] or "")))
    return payload, rows


def _ints_rows(panel, pages=1):
    pid = int(panel["id"])
    root = _panel_root(panel["base_url"])
    opener = _ints_open(panel)
    now_utc = datetime.now(timezone.utc).replace(tzinfo=None)
    f1 = (now_utc - timedelta(hours=24)).strftime("%Y-%m-%d %H:%M:%S")
    f2 = (now_utc + timedelta(hours=24)).strftime("%Y-%m-%d %H:%M:%S")
    probe, top_rows = _ints_page(opener, root, 0, 200, f1, f2, pid, panel=panel)
    try:
        total = int(probe.get("iTotalDisplayRecords") or 0)
    except (TypeError, ValueError):
        total = 0
    seen = set()
    rows = []
    for row in top_rows:
        if row not in seen:
            seen.add(row)
            rows.append(row)
    end = total
    for _page in range(max(1, int(pages))):
        if end <= 200:
            break
        start = max(end - 200, 0)
        _, fresh = _ints_page(opener, root, start, 200, f1, f2, pid, panel=panel)
        for row in fresh:
            if row in seen:
                continue
            seen.add(row)
            rows.append(row)
        if start == 0:
            break
        end = start
    return rows


def _norm_phone(phone):
    digits = re.sub(r"\D", "", phone or "")
    if digits.startswith("00") and len(digits) > 10:
        digits = digits[2:]
    return digits


_COMMON_DIALS = (
    "880", "998", "996", "995", "994", "993", "992", "977", "976", "975", "974", "973", "972", "971", "970",
    "968", "967", "966", "965", "964", "963", "962", "961", "960", "886", "856", "855", "853", "852", "850",
    "692", "691", "690", "689", "688", "687", "686", "685", "683", "682", "681", "680", "679", "678", "677",
    "676", "675", "674", "673", "672", "670", "599", "598", "597", "596", "595", "594", "593", "592", "591",
    "590", "509", "508", "507", "506", "505", "504", "503", "502", "501", "500", "423", "421", "420", "389",
    "387", "386", "385", "383", "382", "381", "380", "378", "377", "376", "375", "374", "373", "372", "371",
    "370", "359", "358", "357", "356", "355", "354", "353", "352", "351", "350", "299", "298", "297", "291",
    "290", "269", "268", "267", "266", "265", "264", "263", "262", "261", "260", "258", "257", "256", "255",
    "254", "253", "252", "251", "250", "249", "248", "246", "245", "244", "243", "242", "241", "240", "239",
    "238", "237", "236", "235", "234", "233", "232", "231", "230", "229", "228", "227", "226", "225", "224",
    "223", "222", "221", "220", "218", "216", "213", "212", "211", "98", "95", "94", "93", "92", "91", "90",
    "86", "84", "82", "81", "66", "65", "64", "63", "62", "61", "60", "58", "57", "56", "55", "54", "53", "52",
    "51", "49", "48", "47", "46", "45", "44", "43", "41", "40", "39", "36", "34", "33", "32", "31", "30", "27",
    "20", "7", "1",
)


def _dial_codes(conn):
    cached = getattr(_dial_codes, "cache", None)
    now_ts = time.time()
    if cached and now_ts - cached[0] < 30:
        return cached[1]
    codes = []
    for row in conn.execute("SELECT dial, prefix FROM countries"):
        for raw in (row["dial"], row["prefix"]):
            code = re.sub(r"\D", "", str(raw or ""))
            if code and code not in codes:
                codes.append(code)
    for code in _COMMON_DIALS:
        if code not in codes:
            codes.append(code)
    codes.sort(key=len, reverse=True)
    _dial_codes.cache = (now_ts, tuple(codes))
    return _dial_codes.cache[1]


def _phone_keys(phone, codes=()):
    n = _norm_phone(phone)
    if not n:
        return []
    keys = {n}
    matched = False
    for cc in codes:
        if n.startswith(cc) and len(n) > len(cc) + 6:
            rest = n[len(cc):]
            nat = rest.lstrip("0") or rest
            keys.update({rest, nat, "0" + nat, cc + nat})
            matched = True
            break
    if n.startswith("0") and len(n) >= 8:
        nat = n.lstrip("0")
        keys.add(nat)
        for cc in codes:
            if nat:
                keys.add(cc + nat)
    elif not matched and 8 <= len(n) <= 11:
        for cc in codes:
            keys.add(cc + n)
    return [key for key in keys if 8 <= len(key) <= 16]


def _hold_for(conn, phone):
    exact = _norm_phone(phone)
    codes = _dial_codes(conn)
    keys = _phone_keys(exact, codes)
    if not keys:
        return None
    marks = ",".join("?" for _ in keys)
    rows = list(conn.execute(f"SELECT * FROM otp_hold WHERE phone IN ({marks})", keys).fetchall())
    for row in rows:
        if row["phone"] == exact and str(row["released_at"] or "") == "":
            return row
    if len(exact) >= 8:
        tail = exact[-8:]
        extra = conn.execute("SELECT * FROM otp_hold WHERE phone LIKE ?", ("%" + tail,)).fetchall()
        seen = {row["phone"] for row in rows}
        for row in extra:
            if row["phone"] not in seen:
                rows.append(row)
    if not rows:
        return None
    if len(rows) == 1:
        return rows[0]
    best = None
    best_score = None
    for row in rows:
        stored = _norm_phone(row["phone"])
        span = 0
        while span < len(stored) and span < len(exact) and stored[-1 - span] == exact[-1 - span]:
            span += 1
        if span < 8:
            continue
        is_exact = 1 if stored == exact else 0
        is_active = 1 if str(row["released_at"] or "") == "" else 0
        created = str(row["created_at"] or "")
        score = (is_active, is_exact, span, created)
        if best_score is None or score > best_score:
            best = row
            best_score = score
    return best


def _claim_hold(conn, phone):
    """Current hold, or recent assignee from otp_log (exact, key variants, or 8-digit suffix)."""
    found = _hold_for(conn, phone)
    if found:
        return found
    exact = _norm_phone(phone)
    keys = _phone_keys(exact, _dial_codes(conn))
    if exact and exact not in keys:
        keys.append(exact)
    keys = [key for key in keys if key]
    if not keys:
        return None
    cutoff = (datetime.now(timezone.utc) - timedelta(hours=72)).strftime("%Y-%m-%dT%H:%M:%SZ")
    marks = ",".join("?" for _ in keys)
    row = conn.execute(
        f"""
        SELECT l.user_id, l.phone, l.app_name, l.country_name, l.source_file, u.telegram_id
        FROM otp_log l
        JOIN users u ON u.id=l.user_id
        WHERE l.phone IN ({marks}) AND l.created_at>=? AND u.status='active'
        ORDER BY l.id DESC
        LIMIT 1
        """,
        (*keys, cutoff),
    ).fetchone()
    if not row and len(exact) >= 8:
        tail = exact[-8:]
        candidates = conn.execute(
            """
            SELECT l.user_id, l.phone, l.app_name, l.country_name, l.source_file, u.telegram_id
            FROM otp_log l
            JOIN users u ON u.id=l.user_id
            WHERE l.phone LIKE ? AND l.created_at>=? AND u.status='active'
            ORDER BY l.id DESC
            LIMIT 8
            """,
            ("%" + tail, cutoff),
        ).fetchall()
        codes = _dial_codes(conn)
        for cand in candidates:
            if _same_sim(cand["phone"], exact, codes):
                row = cand
                break
        if not row and len(candidates) == 1:
            row = candidates[0]
    if not row:
        return None
    country = conn.execute(
        """
        SELECT c.id
        FROM numbers n
        JOIN countries c ON c.id=n.country_id
        LEFT JOIN applications a ON a.id=c.application_id
        WHERE n.phone=?
        ORDER BY CASE WHEN lower(COALESCE(a.name,''))=lower(?) THEN 0 ELSE 1 END,
                 CASE WHEN lower(COALESCE(c.name,''))=lower(?) THEN 0 ELSE 1 END,
                 c.id
        LIMIT 1
        """,
        (row["phone"], row["app_name"] or "", row["country_name"] or ""),
    ).fetchone()
    return {
        "phone": row["phone"],
        "user_id": row["user_id"],
        "telegram_id": str(row["telegram_id"]),
        "app_name": row["app_name"] or "",
        "country_name": row["country_name"] or "",
        "source_file": row["source_file"] if "source_file" in row.keys() else "",
        "country_id": country["id"] if country else None,
    }


def _remember_otp(conn, key, phone, otp, service, body):
    conn.execute(
        "INSERT OR IGNORE INTO otp_recent(key,phone,otp,service,body,created_at) VALUES(?,?,?,?,?,?)",
        (key, _norm_phone(phone), otp, str(service or "")[:40], str(body or "")[:500], now()),
    )
    cutoff = (datetime.now(timezone.utc) - timedelta(hours=3)).strftime("%Y-%m-%dT%H:%M:%SZ")
    conn.execute("DELETE FROM otp_recent WHERE created_at<?", (cutoff,))


def _same_sim(left, right, codes):
    a = _norm_phone(left)
    b = _norm_phone(right)
    if not a or not b:
        return False
    if a == b or a in _phone_keys(b, codes) or b in _phone_keys(a, codes):
        return True
    return len(a) >= 8 and len(b) >= 8 and a[-8:] == b[-8:]


def _late_bind(conn, tg, user, phones):
    codes = _dial_codes(conn)
    assigned = [_norm_phone(phone) for phone in phones if _norm_phone(phone)]
    if not assigned:
        return
    cutoff = (datetime.now(timezone.utc) - timedelta(hours=24)).strftime("%Y-%m-%dT%H:%M:%SZ")
    rows = conn.execute(
        "SELECT phone, otp, service, body FROM otp_recent WHERE created_at>=? ORDER BY created_at",
        (cutoff,),
    ).fetchall()
    for row in rows:
        if not any(_same_sim(row["phone"], phone, codes) for phone in assigned):
            continue
        otp = str(row["otp"] or "")
        if not otp or one(conn, "SELECT id FROM otp_mail WHERE phone=? AND otp=?", (_norm_phone(row["phone"]), otp)):
            continue
        hold = _hold_for(conn, row["phone"])
        if not hold or int(hold["user_id"]) != int(user["id"]):
            continue
        body = str(row["body"] or "")
        if one(conn, "SELECT id FROM otp_mail WHERE user_id=? AND phone=? AND otp=? AND body=?", (hold["user_id"], hold["phone"], otp, str(body or "")[:500])):
            continue
        if one(conn, "SELECT id FROM transactions WHERE idempotency_key=?", (_pay_key(hold["phone"], otp, body),)):
            continue
        try:
            deliver_otp(conn, tg, hold, otp, row["service"], body, group=False)
        except Exception as exc:
            print(f"late otp failed: {type(exc).__name__}", flush=True)


def _stamp_epoch(stamp):
    text = str(stamp or "").strip().replace("Z", "").replace(" ", "T")
    if "." in text:
        text = text.split(".", 1)[0]
    if len(text) < 19:
        return 0
    try:
        return datetime.strptime(text[:19], "%Y-%m-%dT%H:%M:%S").replace(tzinfo=timezone.utc).timestamp()
    except ValueError:
        return 0


def _collapse_parts(conn, pending):
    """One OTP-bot card for each panel forward. Nothing is merged or dropped."""
    return list(pending)


_API_HTTP = {}
_API_HTTP_LOCKS = {}
_V1_GAP = {}
_V1_CLEAN = {}


def _http_json_get(full_url, headers, ctx, timeout=10, slot_key=0):
    parsed = urllib.parse.urlsplit(full_url)
    host = parsed.netloc
    scheme = parsed.scheme.lower()
    path = parsed.path or "/"
    if parsed.query:
        path += "?" + parsed.query
    ckey = (int(slot_key or 0), scheme, host)
    with _PANEL_LOCK:
        lock = _API_HTTP_LOCKS.get(ckey)
        if lock is None:
            lock = threading.Lock()
            _API_HTTP_LOCKS[ckey] = lock
    req_headers = dict(headers or {})
    req_headers.setdefault("Connection", "keep-alive")
    with lock:
        last_exc = None
        for attempt in (1, 2):
            conn_http = _API_HTTP.get(ckey)
            if conn_http is None:
                if scheme == "https":
                    conn_http = _FastHTTPSConnection(host, timeout=timeout, context=ctx)
                else:
                    conn_http = _FastHTTPConnection(host, timeout=timeout)
                _API_HTTP[ckey] = conn_http
            try:
                t0 = time.monotonic()
                conn_http.timeout = timeout
                conn_http.request("GET", path, headers=req_headers)
                res = conn_http.getresponse()
                raw = res.read(1_500_000)
                if getattr(res, "will_close", False):
                    try:
                        conn_http.close()
                    except Exception:
                        pass
                    _API_HTTP.pop(ckey, None)
                if res.status >= 400:
                    if res.status in (502, 503, 504) and attempt == 1:
                        try:
                            conn_http.close()
                        except Exception:
                            pass
                        _API_HTTP.pop(ckey, None)
                        time.sleep(0.15)
                        continue
                    raise urllib.error.HTTPError(full_url, res.status, res.reason, res.headers, io.BytesIO(raw))
                _record_net_rtt(f"p:{slot_key}", time.monotonic() - t0)
                return json.loads(raw.decode("utf-8", "replace"))
            except urllib.error.HTTPError:
                raise
            except (http.client.HTTPException, TimeoutError, OSError, urllib.error.URLError) as exc:
                last_exc = exc
                try:
                    conn_http.close()
                except Exception:
                    pass
                _API_HTTP.pop(ckey, None)
                if attempt == 1:
                    continue
                raise
        raise last_exc or OSError("http failed")


def _v1_target_gap(pid):
    floor = float(VPS_PROFILE["v1_base_gap"])
    rtt = _get_net_rtt(f"p:{pid}")
    if rtt > 0.9:
        return min(3.0, max(floor, round(rtt * 1.15, 2)))
    return floor


def _fetch_one_panel(panel, ctx, start, end):
    pid = int(panel["id"])
    kind = str(panel["kind"] or "")
    rows = []
    if kind == "soty":
        with _PANEL_LOCK:
            cool = float(_SOTY.get("cool") or 0)
            deep = time.time() >= float(_SOTY.get("deep") or 0)
        if cool > time.time():
            return {"pid": pid, "skip": True}
        last_exc = None
        for attempt in (1, 2):
            try:
                rows = list(_soty_rows(panel, 4 if deep else 1))
                with _PANEL_LOCK:
                    if deep:
                        _SOTY["deep"] = time.time() + VPS_PROFILE["soty_deep_span"]
                    _SOTY["cool"] = 0
                return {"pid": pid, "rows": rows, "status": "linked", "ok": True}
            except (TimeoutError, urllib.error.URLError, OSError, json.JSONDecodeError, ValueError) as exc:
                last_exc = exc
                with _PANEL_LOCK:
                    _SOTY["until"] = 0
                    _SOTY["opener"] = None
                if attempt == 1:
                    time.sleep(0.35)
        with _PANEL_LOCK:
            fails = _PANEL_FAIL.get(pid, 0) + 1
            _PANEL_FAIL[pid] = fails
            backoff = min(35, 3 * (2 ** min(fails - 1, 3)))
            _SOTY["cool"] = time.time() + backoff
        return {"pid": pid, "ok": False, "fails": fails, "err": "retry" if fails < 3 else f"err:{type(last_exc).__name__}"[:32]}

    if kind == "user_pass":
        with _PANEL_LOCK:
            slot = _INTS.setdefault(pid, {})
            cool = float(slot.get("cool") or 0)
            deep = time.time() >= float(slot.get("deep") or 0)
        if cool > time.time():
            return {"pid": pid, "skip": True}
        last_exc = None
        for attempt in (1, 2):
            try:
                rows = list(_ints_rows(panel, 4 if deep else 1))
                with _PANEL_LOCK:
                    slot = _INTS.setdefault(pid, {})
                    if deep:
                        slot["deep"] = time.time() + 40
                    slot["ok"] = True
                    slot["told"] = False
                    slot["cool"] = 0
                    _PANEL_FAIL[pid] = 0
                return {"pid": pid, "rows": rows, "status": "linked", "ok": True}
            except (TimeoutError, urllib.error.URLError, OSError, json.JSONDecodeError, ValueError) as exc:
                last_exc = exc
                with _PANEL_LOCK:
                    slot = _INTS.setdefault(pid, {})
                    slot["until"] = 0
                    slot["opener"] = None
                    slot["ok"] = False
                if attempt == 1:
                    time.sleep(0.35)
        with _PANEL_LOCK:
            fails = _PANEL_FAIL.get(pid, 0) + 1
            _PANEL_FAIL[pid] = fails
            backoff = min(35, 3 * (2 ** min(fails - 1, 3)))
            slot = _INTS.setdefault(pid, {})
            slot["cool"] = time.time() + backoff
            told = bool(slot.get("told"))
            if not told and fails >= 3:
                slot["told"] = True
        if not told and fails >= 3:
            print("panel fetch failed", pid, type(last_exc).__name__, flush=True)
        return {"pid": pid, "ok": False, "fails": fails, "err": "retry" if fails < 3 else f"err:{type(last_exc).__name__}"[:32]}

    if str(panel["base_url"] or "").lower().startswith(("http://", "https://")):
        is_v1 = _is_v1_bearer_panel(panel["base_url"], panel["secret"])
        with _PANEL_LOCK:
            next_at = float(_API_NEXT.get(pid) or 0)
            if next_at > time.time():
                return {"pid": pid, "skip": True}
            deep_span = VPS_PROFILE["v1_deep_span"] if is_v1 else VPS_PROFILE["soty_deep_span"]
            deep_api = time.time() >= float(_API_NEXT.get(f"deep{pid}") or 0)
            if deep_api:
                _API_NEXT[f"deep{pid}"] = time.time() + deep_span
        packed = []
        payload = {}
        signatures = set()
        utc_now = datetime.now(timezone.utc)
        near_midnight = utc_now.hour == 0 and utc_now.minute < 20
        v1_start = (utc_now - timedelta(days=1)).strftime("%Y-%m-%d") if (deep_api or near_midnight) else utc_now.strftime("%Y-%m-%d")
        v1_end = utc_now.strftime("%Y-%m-%d")
        req_headers = {"Accept": "application/json", "User-Agent": "Mozilla/5.0 (compatible; SmsZone/1.0)"}
        if is_v1:
            req_headers["Authorization"] = f"Bearer {str(panel['secret'] or '').strip()}"
            ep_url = _v1_messages_url(panel["base_url"])
        else:
            ep_url = str(panel["base_url"] or "").strip()

        hard_err = ""
        soft_err = ""
        retry_after = 0
        max_pages = (2 if deep_api else 1) if is_v1 else (4 if deep_api else 1)
        for page in range(max_pages):
            if is_v1:
                per_pg = "200" if deep_api else "50"
                params = {"start_date": v1_start, "end_date": v1_end, "per_page": per_pg, "page": str(page + 1)}
                full_url = ep_url + ("&" if "?" in ep_url else "?") + urllib.parse.urlencode(params)
            else:
                params = {"token": panel["secret"], "records": "200"}
                if "/api/v1/messages" not in ep_url:
                    params["dt1"] = start
                    params["dt2"] = end
                if page:
                    params.update({"offset": str(page * 200), "start": str(page * 200), "page": str(page + 1)})
                full_url = ep_url + ("&" if "?" in ep_url else "?") + urllib.parse.urlencode(params)

            page_ok = False
            for attempt in (1, 2):
                try:
                    payload = _http_json_get(full_url, req_headers, ctx, timeout=10, slot_key=pid)
                    page_ok = True
                    break
                except urllib.error.HTTPError as exc:
                    code = int(getattr(exc, "code", 0) or 0)
                    if code == 401:
                        hard_err = "auth error"
                        retry_after = 25
                        break
                    if code == 429:
                        try:
                            ra = int((exc.headers.get("Retry-After") if exc.headers else None) or 0)
                        except (TypeError, ValueError):
                            ra = 0
                        soft_err = "rate limit"
                        retry_after = max(8, min(35, ra or 8))
                        if is_v1:
                            with _PANEL_LOCK:
                                _V1_CLEAN[pid] = 0
                                _V1_GAP[pid] = min(6.0, max(2.5, float(_V1_GAP.get(pid, 1.5)) * 1.5))
                        break
                    soft_err = f"http {code}"
                    if attempt == 1 and code >= 500:
                        time.sleep(0.25)
                        continue
                    break
                except (http.client.HTTPException, TimeoutError, urllib.error.URLError, OSError, json.JSONDecodeError, ValueError) as exc:
                    soft_err = f"net:{type(exc).__name__}"[:32]
                    if attempt == 1:
                        time.sleep(0.25)
                        continue
                    break

            if not page_ok:
                break
            if isinstance(payload, dict) and (payload.get("success") is False or str(payload.get("status") or "").lower() == "error"):
                err_obj = payload.get("error") if isinstance(payload.get("error"), dict) else {}
                err_txt = str(err_obj.get("code") or payload.get("message") or "error")[:40]
                hard_err = err_txt
                break
            chunk = (
                payload if isinstance(payload, list)
                else payload.get("data") or payload.get("records") or payload.get("sms") or payload.get("messages") or payload.get("aaData") or payload.get("rows") or payload.get("result") or payload.get("items") or []
            )
            if isinstance(chunk, dict):
                chunk = list(chunk.values())
            if not isinstance(chunk, list) or not chunk:
                break
            signature = json.dumps(chunk[0], default=str)[:180] if chunk else ""
            if signature in signatures:
                break
            signatures.add(signature)
            packed.extend(chunk)
            pag = payload.get("pagination") if isinstance(payload, dict) and isinstance(payload.get("pagination"), dict) else {}
            try:
                reported = int(
                    pag.get("total")
                    if pag.get("total") is not None
                    else ((payload or {}).get("count") if isinstance(payload, dict) and payload.get("count") is not None else (payload or {}).get("total") or len(packed))
                )
            except (TypeError, ValueError, AttributeError):
                reported = len(packed)
            if is_v1:
                try:
                    last_pg = int(pag.get("last_page") or 1)
                except (TypeError, ValueError):
                    last_pg = 1
                if page + 1 >= last_pg:
                    break
            elif len(chunk) < 100 or len(packed) >= reported:
                break

        if (hard_err or soft_err) and not packed:
            with _PANEL_LOCK:
                fails = _PANEL_FAIL.get(pid, 0) + 1
                _PANEL_FAIL[pid] = fails
                cooldown = retry_after or min(30, 2 * (2 ** min(fails - 1, 3)))
                _API_NEXT[pid] = time.time() + cooldown
            err_label = hard_err or (soft_err if fails >= 3 else "")
            return {"pid": pid, "ok": False, "fails": fails, "err": err_label}

        with _PANEL_LOCK:
            _PANEL_FAIL[pid] = 0
            if is_v1:
                clean_n = _V1_CLEAN.get(pid, 0) + 1
                _V1_CLEAN[pid] = clean_n
                target_gap = _v1_target_gap(pid)
                gap = float(_V1_GAP.get(pid, target_gap))
                if clean_n >= 5 and gap > target_gap:
                    gap = max(target_gap, round(gap - 0.35, 2))
                    _V1_GAP[pid] = gap
                    _V1_CLEAN[pid] = 0
                elif clean_n >= 3 and gap < target_gap:
                    gap = target_gap
                    _V1_GAP[pid] = gap
                _API_NEXT[pid] = time.time() + gap
            else:
                _API_NEXT[pid] = time.time() + (6 if "/api/v1/messages" in ep_url else VPS_PROFILE["v1_base_gap"])

        got = len(packed)
        pag = payload.get("pagination") if isinstance(payload, dict) and isinstance(payload.get("pagination"), dict) else {}
        try:
            if pag.get("total") is not None:
                count = int(pag.get("total"))
            elif isinstance(payload, dict) and payload.get("count") is not None:
                count = int(payload.get("count"))
            elif isinstance(payload, dict) and payload.get("total") is not None:
                count = int(payload.get("total"))
            else:
                count = got
        except (TypeError, ValueError):
            count = got

        for rec in packed if isinstance(packed, list) else []:
            if isinstance(rec, (list, tuple)) and len(rec) >= 3:
                if len(rec) >= 6:
                    rows.append((str(rec[3] or ""), str(rec[2] or ""), str(rec[5] or ""), "", str(rec[0] or ""), ""))
                else:
                    rows.append((str(rec[0] or ""), str(rec[1] or ""), str(rec[2] or ""), "", "", ""))
            elif isinstance(rec, dict):
                place = str(rec.get("range") or rec.get("range_name") or "").split("(")[0].strip().split()
                raw_otp = str(rec.get("otp") or rec.get("code") or rec.get("pin") or "").strip()
                rows.append((
                    str(rec.get("cli") or rec.get("sender") or rec.get("service") or rec.get("source") or ""),
                    str(rec.get("num") or rec.get("number") or rec.get("phone") or ""),
                    str(rec.get("message") or rec.get("sms") or rec.get("body") or rec.get("content") or rec.get("text") or rec.get("msg") or rec.get("sms_text") or ""),
                    place[0] if place else "",
                    str(rec.get("time") or rec.get("dt") or rec.get("received_at") or rec.get("created_at") or ""),
                    raw_otp,
                ))
        return {"pid": pid, "rows": rows, "count": count, "status": f"count {count}", "ok": True}
    return {"pid": pid, "skip": True}


def maybe_otp(conn, tg):
    global _OTP_POLL_AT
    if time.time() - _OTP_POLL_AT < float(VPS_PROFILE["poll_gap"]):
        return
    _OTP_POLL_AT = time.time()
    _ensure_flow(conn)
    if setting(conn, "otp_batch", "0") != "0":
        set_setting(conn, "otp_batch", "0")
    panels = conn.execute(
        "SELECT id, name, kind, base_url, username, secret, last_status FROM panels WHERE is_enabled=1 AND length(secret)>=4"
    ).fetchall()
    if not panels:
        return
    panels = sorted(panels, key=lambda panel: 0 if str(panel["base_url"] or "").startswith("https://") else 1)
    ctx = ssl.create_default_context() if os.environ.get("TELEGRAM_SSL_VERIFY", "0") == "1" else ssl._create_unverified_context()
    start = (datetime.now(timezone.utc) - timedelta(hours=24)).strftime("%Y-%m-%d %H:%M:%S")
    end = (datetime.now(timezone.utc) + timedelta(hours=24)).strftime("%Y-%m-%d %H:%M:%S")

    futures = {_PANEL_POOL.submit(_fetch_one_panel, dict(p), ctx, start, end): p for p in panels}
    done_iter = []
    try:
        for fut in as_completed(list(futures.keys()), timeout=25):
            done_iter.append(fut)
            panel = futures[fut]
            pid = int(panel["id"])
            try:
                res = fut.result()
            except Exception as exc:
                res = {"pid": pid, "ok": False, "err": f"err:{type(exc).__name__}"[:32]}
            _process_panel_result(conn, tg, panel, pid, res)
    except Exception:
        for fut, panel in futures.items():
            if fut in done_iter:
                continue
            if fut.done():
                pid = int(panel["id"])
                try:
                    res = fut.result()
                except Exception as exc:
                    res = {"pid": pid, "ok": False, "err": f"err:{type(exc).__name__}"[:32]}
                _process_panel_result(conn, tg, panel, pid, res)


def _process_panel_result(conn, tg, panel, pid, res):
    if res.get("skip"):
        return
    if not res.get("ok"):
        err = str(res.get("err") or "")
        if err and str(panel["last_status"] or "") != err:
            conn.execute("UPDATE panels SET last_status=?, last_sync_at=? WHERE id=?", (err[:40], now(), pid))
        return

    if "count" in res:
        count = int(res["count"])
        prev_st = str(panel["last_status"] or "")
        if _API_COUNT.get(pid) != count or prev_st.startswith(("http ", "auth ", "err", "net:", "rate ", "retry", "saved", "queued")):
            _API_COUNT[pid] = count
            conn.execute("UPDATE panels SET last_status=?, last_sync_at=? WHERE id=?", (f"count {count}", now(), pid))
            print(f"panel count {count}", flush=True)
    elif str(panel["last_status"] or "") != "linked":
        conn.execute("UPDATE panels SET last_status=?, last_sync_at=? WHERE id=?", ("linked", now(), pid))

    rows = res.get("rows") or []
    fresh = []
    keyed = []
    for item in rows:
        service, num, body = item[0], item[1], item[2]
        hint = item[3] if len(item) > 3 else ""
        stamp = item[4] if len(item) > 4 else ""
        raw_otp = item[5] if len(item) > 5 else ""
        phone = re.sub(r"\D", "", num)
        if not phone:
            continue
        otp = extract_otp(body)
        if not otp and raw_otp:
            c_otp = re.sub(r"\D", "", raw_otp)
            if 4 <= len(c_otp) <= 8:
                otp = c_otp
            elif re.fullmatch(r"[A-Za-z0-9-]{4,12}", raw_otp) and sum(c.isdigit() for c in raw_otp) >= 2:
                otp = raw_otp
        old_key = hashlib.sha256(f"{panel['id']}|{phone}|{otp}|{body[:80]}".encode()).hexdigest()
        new_key = hashlib.sha256(f"{panel['id']}|{phone}|{stamp}|{body}".encode()).hexdigest() if body else hashlib.sha256(f"{panel['id']}|{phone}|{stamp}||{otp}".encode()).hexdigest()
        fresh.append((service, phone, body, otp, new_key, old_key, hint, stamp))
        keyed.append(old_key)
        keyed.append(new_key)
    seen_keys = set()
    for offset in range(0, len(keyed), 80):
        chunk = keyed[offset:offset + 80]
        marks = ",".join("?" for _ in chunk)
        for row in conn.execute(f"SELECT key FROM otp_seen WHERE key IN ({marks})", chunk):
            seen_keys.add(row["key"])
    pending = []
    claimed = set()
    remembered = now()
    for service, phone, body, otp, new_key, old_key, hint, stamp in fresh:
        if new_key in seen_keys:
            continue
        if not str(stamp or "").strip() and old_key in seen_keys and old_key not in claimed:
            claimed.add(old_key)
            conn.execute("INSERT OR IGNORE INTO otp_seen(key,created_at) VALUES(?,?)", (new_key, remembered))
            continue
        claimed.add(old_key)
        hold = _claim_hold(conn, phone)
        pending.append((service, phone, body, otp, new_key, hold, hint, _stamp_epoch(stamp)))
    pending = _collapse_parts(conn, pending)
    pending.sort(key=lambda item: -item[7])

    seen_now = set()
    dm_tasks = []
    group_tasks = []
    remember_rows = []
    silent_seen_keys = []
    batch_pay_keys = set()
    batch_sms_phones = set()

    for service, phone, body, otp, key, hold, hint, _epoch in pending:
        if key in seen_now or one(conn, "SELECT key FROM otp_seen WHERE key=?", (key,)):
            continue
        seen_now.add(key)
        if otp:
            remember_rows.append((key, phone, otp, service, body))
        shown_service = _panel_service(service, body, hold)
        eff_otp = otp or (extract_otp(body) if hold else "")
        if hold and eff_otp:
            if _is_telegram(service, body, hold["app_name"] if hold else ""):
                silent_seen_keys.append(key)
                continue
            h_phone = hold["phone"]
            clean_srv = _panel_service(service, body, hold)[:40]
            src_file = hold["source_file"] if "source_file" in hold.keys() else ""
            pay_key = _pay_key(h_phone, eff_otp, body)
            already_paid = (pay_key in batch_pay_keys) or bool(one(conn, "SELECT id FROM transactions WHERE idempotency_key=?", (pay_key,)))
            batch_pay_keys.add(pay_key)
            preview_rate = 0 if already_paid else _country_rate(conn, hold)
            face_service = clean_srv if clean_srv and clean_srv != "OTP" else (hold["app_name"] or "OTP")
            if _is_uber(face_service, body, hold["app_name"]):
                face_service = "Uber"
            face_otp = _face_code(face_service, body, hold["app_name"], eff_otp)
            user_card, user_kb = otp_face(conn, h_phone, face_service, hold["country_name"], face_otp, False, hold["country_id"], body=body, earned_micro=preview_rate)
            group_card, group_kb = otp_face(conn, h_phone, face_service, hold["country_name"], face_otp, True, hold["country_id"], body=body)
            dm_tasks.append({
                "kind": "otp",
                "key": key,
                "hold": hold,
                "phone": h_phone,
                "telegram_id": hold["telegram_id"],
                "otp": eff_otp,
                "mail_otp": eff_otp,
                "service": clean_srv,
                "face_service": face_service,
                "country_name": hold["country_name"],
                "source_file": src_file,
                "body": body,
                "user_card": user_card,
                "user_kb": user_kb,
                "group_card": group_card,
                "group_kb": group_kb,
                "rate": preview_rate,
                "face_otp": face_otp,
            })
        elif hold:
            if _is_telegram(service, body, hold["app_name"] if hold else ""):
                silent_seen_keys.append(key)
                continue
            shown = shown_service if shown_service and shown_service != "OTP" else (hold["app_name"] or "OTP")
            if _is_uber(shown, body, hold["app_name"]):
                shown = "Uber"
            h_phone = hold["phone"]
            country_name = hold["country_name"] or hint
            src_file = hold["source_file"] if "source_file" in hold.keys() else ""
            rate = _country_rate(conn, hold)
            sms_key = _pay_key(h_phone, "sms", body)
            sms_seen = ((hold["user_id"], h_phone) in batch_sms_phones) or bool(_recent_sms_pay(conn, hold["user_id"], h_phone))
            already_sms = sms_seen or (sms_key in batch_pay_keys) or bool(one(conn, "SELECT id FROM transactions WHERE idempotency_key=?", (sms_key,)))
            batch_sms_phones.add((hold["user_id"], h_phone))
            batch_pay_keys.add(sms_key)
            eff_rate = 0 if already_sms else rate
            face_otp = _face_code(shown, body, hold["app_name"], "")
            user_card, user_kb = otp_face(conn, h_phone, shown, country_name, face_otp, False, hold["country_id"], body=body, earned_micro=eff_rate)
            group_card, group_kb = otp_face(conn, h_phone, shown, country_name, face_otp, True, hold["country_id"], body=body)
            dm_tasks.append({
                "kind": "sms",
                "key": key,
                "hold": hold,
                "phone": h_phone,
                "telegram_id": hold["telegram_id"],
                "otp": face_otp,
                "mail_otp": "SMS",
                "service": shown,
                "face_service": shown,
                "country_name": country_name,
                "source_file": src_file,
                "body": body,
                "user_card": user_card,
                "user_kb": user_kb,
                "group_card": group_card,
                "group_kb": group_kb,
                "rate": eff_rate,
                "sms_key": sms_key,
                "face_otp": face_otp,
            })
        else:
            if _is_uber(shown_service, body, ""):
                shown_service = "Uber"
            face_otp = _face_code(shown_service, body, "", otp)
            card, kb = otp_face(conn, phone, shown_service, hint, face_otp, True, body=body)
            resolved_cty = hint or _flow_country(conn, phone, None)
            group_tasks.append({
                "held": False,
                "key": key,
                "phone": phone,
                "service": shown_service,
                "country": resolved_cty,
                "otp": otp,
                "body": body,
                "card": card,
                "kb": kb,
            })

    if remember_rows or silent_seen_keys:
        conn.execute("BEGIN")
        try:
            for rkey, rphone, rotp, rsrv, rbody in remember_rows:
                _remember_otp(conn, rkey, rphone, rotp, rsrv, rbody)
            stamp = now()
            for skey in silent_seen_keys:
                conn.execute("INSERT OR IGNORE INTO otp_seen(key,created_at) VALUES(?,?)", (skey, stamp))
            conn.execute("COMMIT")
        except Exception:
            conn.execute("ROLLBACK")

    # Phase 2: Parallel DM delivery burst across pooled TLS sockets
    dm_results = []
    if len(dm_tasks) == 1:
        t = dm_tasks[0]
        try:
            sent = tg.send(t["telegram_id"], t["user_card"], t["user_kb"])
        except Exception:
            sent = {"ok": False, "description": "network"}
        dm_results.append((t, sent))
    elif dm_tasks:
        dm_futs = {_OTP_SEND_POOL.submit(tg.send, t["telegram_id"], t["user_card"], t["user_kb"]): t for t in dm_tasks}
        for fut in as_completed(list(dm_futs.keys())):
            t = dm_futs[fut]
            try:
                sent = fut.result()
            except Exception:
                sent = {"ok": False, "description": "network"}
            dm_results.append((t, sent))

    # Phase 3: Single SQLite batch commit for delivered DMs
    sent_count = 0
    refresh_holds = []
    if dm_results:
        stamp = now()
        conn.execute("BEGIN")
        try:
            for t, sent in dm_results:
                closed = _dm_closed(sent)
                if not sent.get("ok") and not closed:
                    seen_now.discard(t["key"])
                    continue
                hold = t["hold"]
                try:
                    _remember_mail(
                        conn, hold["user_id"], t["phone"], t["mail_otp"], t["service"],
                        t["body"], country_name=t["country_name"], source_file=t["source_file"],
                    )
                    _mark_number_used(conn, t["phone"], hold["country_id"], hold["app_name"])
                    if t["kind"] == "otp":
                        _credit_hold(conn, hold, t["phone"], t["otp"], t["body"], t["service"])
                        _note_live(conn, t["phone"], t["face_service"], t["country_name"], t["otp"], body=t["body"])
                    else:
                        if t["rate"] > 0 and not one(conn, "SELECT id FROM transactions WHERE idempotency_key=?", (t["sms_key"],)):
                            add_tx(conn, hold["user_id"], "earning", t["rate"], t["sms_key"], t["service"])
                            _credit_referral_commission(conn, hold["user_id"], t["rate"], t["sms_key"])
                            set_setting(conn, f"dry:{hold['user_id']}", "0")
                        _note_live(conn, t["phone"], t["service"], t["country_name"], t["face_otp"], body=t["body"])
                        _PING_AT[t["phone"]] = time.time()
                    conn.execute("INSERT OR IGNORE INTO otp_seen(key,created_at) VALUES(?,?)", (t["key"], stamp))
                    sent_count += 1
                    if sent.get("ok"):
                        _mark_card(hold["user_id"], t["phone"], t["otp"] if t["kind"] == "otp" else t["face_otp"])
                        if t["kind"] == "otp":
                            refresh_holds.append(hold)
                    group_tasks.append({
                        "held": True,
                        "key": t["key"],
                        "card": t["group_card"],
                        "kb": t["group_kb"],
                    })
                except Exception as exc:
                    seen_now.discard(t["key"])
                    print(f"otp item failed: {type(exc).__name__}", flush=True)
            conn.execute("COMMIT")
        except Exception:
            conn.execute("ROLLBACK")
            raise
        for hold in refresh_holds:
            try:
                _refresh_number_card(conn, tg, hold)
            except Exception:
                pass

    # Phase 4: Parallel OTP Group posting across all forwarder bots
    if group_tasks:
        chat = setting(conn, "otp_chat", "-1003416050076").strip()
        grp_results = []
        if len(group_tasks) == 1:
            gt = group_tasks[0]
            order = _next_forward_order()
            try:
                res_g = _post_group_net(chat, order, gt["card"], gt["kb"])
            except Exception:
                res_g = (False, "", 0, "", "fail")
            grp_results.append((gt, res_g))
        else:
            grp_futs = {}
            for gt in group_tasks:
                order = _next_forward_order()
                grp_futs[_OTP_SEND_POOL.submit(_post_group_net, chat, order, gt["card"], gt["kb"])] = gt
            for fut in as_completed(list(grp_futs.keys())):
                gt = grp_futs[fut]
                try:
                    res_g = fut.result()
                except Exception:
                    res_g = (False, "", 0, "", "fail")
                grp_results.append((gt, res_g))

        stamp = now()
        due = int(time.time()) + 24 * 3600
        conn.execute("BEGIN")
        try:
            for gt, (ok, bot_tok, mid, migrated, err) in grp_results:
                if migrated and migrated != chat:
                    chat = migrated
                    set_setting(conn, "otp_chat", chat)
                    print("otp_chat", chat, flush=True)
                if ok and mid:
                    try:
                        conn.execute(
                            "INSERT OR IGNORE INTO otp_group_msg(chat_id,message_id,bot_token,created_at,delete_at) VALUES(?,?,?,?,?)",
                            (str(chat), mid, bot_tok, stamp, due),
                        )
                    except Exception:
                        pass
                if not gt["held"]:
                    if not ok:
                        seen_now.discard(gt["key"])
                        if err:
                            print("otp forward failed:", err, flush=True)
                        continue
                    try:
                        _note_live(conn, gt["phone"], gt["service"], gt["country"], gt["otp"], body=gt["body"])
                        conn.execute("INSERT OR IGNORE INTO otp_seen(key,created_at) VALUES(?,?)", (gt["key"], stamp))
                        sent_count += 1
                    except Exception as exc:
                        seen_now.discard(gt["key"])
                        print(f"otp item failed: {type(exc).__name__}", flush=True)
                elif not ok and err:
                    print("otp forward failed:", err, flush=True)
            conn.execute("COMMIT")
        except Exception:
            conn.execute("ROLLBACK")
            raise

    if sent_count > 0:
        sent_now = int(setting(conn, "otp_batch", "0") or 0) + sent_count
        set_setting(conn, "otp_batch", str(sent_now))



def maybe_purge_otp_group(conn, tg):
    """Delete OTP group messages after 24 hours. Uses the same bot that posted them."""
    due = int(time.time())
    rows = list(conn.execute(
        "SELECT id, chat_id, message_id, bot_token FROM otp_group_msg WHERE delete_at<=? ORDER BY id LIMIT 40",
        (due,),
    ))
    if not rows:
        return
    for row in rows:
        token = str(row["bot_token"] or "")
        sender = _otp_sender(token) if token else tg
        res = sender.call(
            "deleteMessage",
            {"chat_id": row["chat_id"], "message_id": int(row["message_id"])},
            timeout=8,
        )
        ok = bool(res.get("ok"))
        desc = str(res.get("description") or "").lower()
        gone = any(word in desc for word in ("message to delete not found", "message can't be deleted", "message not found", "chat not found"))
        if ok or gone:
            conn.execute("DELETE FROM otp_group_msg WHERE id=?", (row["id"],))
        else:
            # Retry later; do not block the queue on one stuck row.
            conn.execute(
                "UPDATE otp_group_msg SET delete_at=? WHERE id=?",
                (due + 900, row["id"]),
            )


_USER_HEADERS = [
    "Name", "Username", "Telegram ID", "Status", "Balance",
    "SMS", "Earned", "Joined", "Referred By", "Pay Accounts",
]


def users_export_rows(conn):
    pay_map = {}
    for pr in conn.execute("SELECT user_id, kind, value FROM pay_accounts ORDER BY kind"):
        pay_map.setdefault(int(pr["user_id"]), {})[str(pr["kind"])] = str(pr["value"])
    ref_map = {
        int(r["id"]): str(r["telegram_id"])
        for r in conn.execute("SELECT id, telegram_id FROM users")
    }
    rows = conn.execute(
        """
        SELECT u.id, u.first_name, u.username, u.telegram_id, u.status, u.created_at, u.referred_by,
               (SELECT COALESCE(SUM(amount_micro),0) FROM transactions t WHERE t.user_id=u.id) bal,
               (SELECT COALESCE(SUM(sms_count),0) FROM sms_traffic s WHERE s.user_id=u.id) + (SELECT COUNT(*) FROM otp_mail m WHERE m.user_id=u.id) sms,
               (SELECT COALESCE(SUM(CASE WHEN t.type='earning' THEN t.amount_micro ELSE 0 END),0) FROM transactions t WHERE t.user_id=u.id) earned
        FROM users u ORDER BY bal DESC, u.id
        """
    ).fetchall()
    out = []
    for r in rows:
        uid = int(r["id"])
        ref_tid = ref_map.get(int(r["referred_by"]), "") if r["referred_by"] else ""
        pays = pay_map.get(uid)
        pay_json = json.dumps(pays, ensure_ascii=False) if pays else ""
        out.append([
            r["first_name"] or "",
            r["username"] or "",
            str(r["telegram_id"]),
            r["status"] or "active",
            format_usd(r["bal"]),
            int(r["sms"] or 0),
            format_usd(r["earned"]),
            r["created_at"] or "",
            ref_tid,
            pay_json,
        ])
    return out


def users_export_xlsx(conn):
    rows = users_export_rows(conn)
    sheet = [_USER_HEADERS] + rows
    return "SMS-ZONE-users.xlsx", xlsx_bytes([("Users", sheet)]), len(rows)


def users_export_csv(conn):
    rows = users_export_rows(conn)
    buf = io.StringIO()
    writer = csv.writer(buf)
    writer.writerow(_USER_HEADERS)
    for row in rows:
        writer.writerow(row)
    return "SMS-ZONE-users.csv", buf.getvalue().encode("utf-8-sig"), len(rows)


def users_export_txt(conn):
    rows = users_export_rows(conn)
    lines = [" | ".join(_USER_HEADERS)]
    for row in rows:
        cleaned = [str(v).replace("\r", " ").replace("\n", " ").replace("|", "/") for v in row]
        lines.append(" | ".join(cleaned))
    return "SMS-ZONE-users.txt", ("\n".join(lines) + "\n").encode("utf-8"), len(rows)


def _col_letters_to_idx(ref):
    m = re.match(r"([A-Za-z]+)", str(ref or ""))
    if not m:
        return None
    idx = 0
    for ch in m.group(1).upper():
        idx = idx * 26 + (ord(ch) - 64)
    return idx - 1


def _parse_xlsx_rows(raw_bytes):
    if len(raw_bytes) > 10_000_000:
        raise ValueError("Excel file is too large (max 10 MB).")
    try:
        zf = zipfile.ZipFile(io.BytesIO(raw_bytes), "r")
    except zipfile.BadZipFile as exc:
        raise ValueError("Invalid Excel (.xlsx) file.") from exc
    with zf:
        names = zf.namelist()
        shared = []
        if "xl/sharedStrings.xml" in names:
            info = zf.getinfo("xl/sharedStrings.xml")
            if info.file_size > 25_000_000:
                raise ValueError("Excel sharedStrings is too large.")
            root = ET.fromstring(zf.read("xl/sharedStrings.xml"))
            for si in root:
                if not si.tag.endswith("si"):
                    continue
                parts = []
                for child in si:
                    if child.tag.endswith("t"):
                        parts.append(child.text or "")
                    elif child.tag.endswith("r"):
                        for sub in child:
                            if sub.tag.endswith("t"):
                                parts.append(sub.text or "")
                shared.append("".join(parts))

        sheet_name = None
        if "xl/worksheets/sheet1.xml" in names:
            sheet_name = "xl/worksheets/sheet1.xml"
        else:
            candidates = sorted(n for n in names if re.fullmatch(r"xl/worksheets/sheet\d+\.xml", n))
            if candidates:
                sheet_name = candidates[0]
        if not sheet_name:
            raise ValueError("No worksheet found inside the Excel (.xlsx) file.")
        info = zf.getinfo(sheet_name)
        if info.file_size > 25_000_000:
            raise ValueError("Excel worksheet is too large.")
        sroot = ET.fromstring(zf.read(sheet_name))
        rows = []
        for row_el in sroot.iter():
            if not row_el.tag.endswith("row"):
                continue
            cells = {}
            seq = 0
            for c_el in row_el:
                if not c_el.tag.endswith("c"):
                    continue
                col_idx = _col_letters_to_idx(c_el.attrib.get("r", ""))
                if col_idx is None:
                    col_idx = seq
                seq = col_idx + 1
                ctype = c_el.attrib.get("t", "")
                val = ""
                if ctype == "s":
                    v_el = next((x for x in c_el if x.tag.endswith("v")), None)
                    if v_el is not None and (v_el.text or "").strip().isdigit():
                        sidx = int((v_el.text or "").strip())
                        val = shared[sidx] if 0 <= sidx < len(shared) else ""
                elif ctype == "inlineStr":
                    parts = [el.text or "" for el in c_el.iter() if el.tag.endswith("t")]
                    val = "".join(parts)
                elif ctype == "b":
                    v_el = next((x for x in c_el if x.tag.endswith("v")), None)
                    val = "1" if (v_el is not None and (v_el.text or "").strip() == "1") else "0"
                else:
                    v_el = next((x for x in c_el if x.tag.endswith("v")), None)
                    if v_el is not None and v_el.text is not None:
                        val = v_el.text
                cells[col_idx] = str(val).strip()
            if cells:
                max_col = max(cells)
                row_list = [cells.get(i, "") for i in range(max_col + 1)]
                if any(cell != "" for cell in row_list):
                    rows.append(row_list)
        return rows


def _parse_money_micro(raw):
    s = str(raw or "").strip()
    if not s:
        return None
    s = re.sub(r"(?i)\b(?:usd|usdt)\b", "", s)
    s = s.replace("$", "").replace(",", "").strip()
    if not s or not re.fullmatch(r"-?\d+(?:\.\d+)?", s):
        return None
    try:
        val = Decimal(s)
    except InvalidOperation:
        return None
    if val < 0:
        val = Decimal("0")
    if val > Decimal("100000000"):
        val = Decimal("100000000")
    return int((val * MICRO).quantize(Decimal("1")))


def _parse_int_opt(raw):
    s = str(raw or "").replace(",", "").strip()
    if not s:
        return None
    m = re.fullmatch(r"\d+(?:\.0+)?", s)
    if not m:
        return None
    return max(0, min(10_000_000, int(float(s))))


def _norm_header_key(raw):
    h = re.sub(r"[^a-z0-9]+", " ", str(raw or "").lower()).strip()
    if h in {"telegram id", "tg id", "uid", "user id", "chat id", "telegram"}:
        return "telegram_id"
    if h == "id":
        return "id_or_tid"
    if h in {"name", "first name", "fullname", "full name", "display name"}:
        return "first_name"
    if h in {"username", "user name", "handle", "tg username"}:
        return "username"
    if h in {"status", "state", "account status"}:
        return "status"
    if h in {"balance", "bal", "usd", "wallet", "amount", "balance usd"}:
        return "balance"
    if h in {"sms", "otp", "otps", "sms count", "total sms", "valid sms"}:
        return "sms"
    if h in {"earned", "total earned", "total earn", "earn", "earning"}:
        return "earned"
    if h in {"joined", "created", "created at", "joined at", "date"}:
        return "joined"
    if h in {"referred by", "referrer", "ref by", "ref", "invited by"}:
        return "referred_by"
    if h in {"pay accounts", "payout accounts", "wallets", "payment accounts"}:
        return "pay_accounts"
    return None


def _norm_status(raw):
    s = str(raw or "").strip().lower()
    if s in {"blocked", "block", "ban", "banned", "disabled", "0", "false"}:
        return "blocked"
    if s in {"active", "ok", "enabled", "1", "true"}:
        return "active"
    return None


def _parse_pay_accounts(raw):
    s = str(raw or "").strip()
    if not s:
        return {}
    if s.startswith("{"):
        try:
            obj = json.loads(s)
            if isinstance(obj, dict):
                return {
                    re.sub(r"[^a-z0-9_]", "", str(k).lower())[:24]: str(v).strip()[:160]
                    for k, v in obj.items()
                    if str(k).strip() and str(v).strip()
                }
        except json.JSONDecodeError:
            pass
    out = {}
    for part in re.split(r"[;\n]+", s):
        if "=" in part:
            k, v = part.split("=", 1)
        elif ":" in part:
            k, v = part.split(":", 1)
        else:
            continue
        ck = re.sub(r"[^a-z0-9_]", "", k.strip().lower())[:24]
        cv = v.strip()[:160]
        if ck and cv:
            out[ck] = cv
    return out


def _map_table_rows(rows):
    if not rows:
        return []
    header_map = {}
    for idx, cell in enumerate(rows[0]):
        key = _norm_header_key(cell)
        if key:
            header_map[idx] = key

    has_tid_col = any(v in {"telegram_id", "id_or_tid"} for v in header_map.values())
    if has_tid_col or len(header_map) >= 2:
        # Resolve id_or_tid -> telegram_id if no explicit telegram_id column exists
        if "telegram_id" not in header_map.values():
            for idx, v in list(header_map.items()):
                if v == "id_or_tid":
                    header_map[idx] = "telegram_id"
                    break
        records = []
        for row in rows[1:]:
            if not any(str(c or "").strip() for c in row):
                continue
            rec = {}
            for idx, key in header_map.items():
                if key == "id_or_tid" or idx >= len(row):
                    continue
                rec[key] = str(row[idx] or "").strip()
            tid_digits = re.sub(r"\D", "", rec.get("telegram_id", ""))
            if not re.fullmatch(r"\d{5,20}", tid_digits):
                continue
            rec["telegram_id"] = tid_digits
            records.append(rec)
        return records

    # No recognized header: parse each row flexibly
    records = []
    for row in rows:
        rec = _parse_free_line(" | ".join(str(c or "").strip() for c in row if str(c or "").strip()))
        if rec:
            records.append(rec)
    return records


def _parse_free_line(line):
    line = str(line or "").strip()
    if not line or line.startswith("#"):
        return None
    # Split by |, tab, comma, semicolon, or whitespace
    if "|" in line:
        tokens = [t.strip() for t in line.split("|") if t.strip()]
    elif "\t" in line:
        tokens = [t.strip() for t in line.split("\t") if t.strip()]
    elif "," in line:
        tokens = [t.strip() for t in next(csv.reader([line])) if t.strip()]
    elif ";" in line:
        tokens = [t.strip() for t in line.split(";") if t.strip()]
    else:
        tokens = line.split()

    tid = ""
    username = ""
    status = None
    bal_str = ""
    name_parts = []
    for tok in tokens:
        clean = tok.strip()
        if not tid and re.fullmatch(r"(?:uid|id|tg)?[:=]?\d{5,20}", clean, re.I):
            tid = re.sub(r"\D", "", clean)
            continue
        if not username and clean.startswith("@") and len(clean) >= 4:
            username = clean.lstrip("@")[:32]
            continue
        st_try = _norm_status(clean)
        if st_try and status is None:
            status = st_try
            continue
        if not bal_str and re.fullmatch(r"\$?\d+(?:\.\d+)?(?:\s*(?:usd|usdt))?", clean, re.I):
            bal_str = clean
            continue
        name_parts.append(clean)
    if not tid:
        m = re.search(r"\b(\d{5,20})\b", line)
        if not m:
            return None
        tid = m.group(1)
    rec = {"telegram_id": tid}
    if username:
        rec["username"] = username
    if status:
        rec["status"] = status
    if bal_str:
        rec["balance"] = bal_str
    if name_parts:
        rec["first_name"] = " ".join(name_parts)[:64]
    return rec


def _parse_kv_blocks(text):
    kv_re = re.compile(r"^\s*([A-Za-z][A-Za-z0-9 _]{1,28}?)\s*[:=]\s*(.+?)\s*$")
    blocks = re.split(r"(?:\r?\n\s*){2,}|^\s*[-─=]{3,}\s*$", text, flags=re.M)
    records = []
    for blk in blocks:
        rec = {}
        for line in blk.splitlines():
            m = kv_re.match(line)
            if not m:
                continue
            key = _norm_header_key(m.group(1))
            if key == "id_or_tid":
                key = "telegram_id"
            if key:
                rec[key] = m.group(2).strip()
        tid_digits = re.sub(r"\D", "", rec.get("telegram_id", ""))
        if re.fullmatch(r"\d{5,20}", tid_digits):
            rec["telegram_id"] = tid_digits
            records.append(rec)
    return records


def _parse_user_records(raw_bytes, filename=""):
    low = str(filename or "").lower()
    is_xlsx = low.endswith(".xlsx") or raw_bytes[:4] == b"PK\x03\x04"
    if is_xlsx:
        rows = _parse_xlsx_rows(raw_bytes)
        records = _map_table_rows(rows)
        if not records:
            raise ValueError("No valid user rows found in the Excel file.")
        return records

    try:
        text = raw_bytes.decode("utf-8-sig")
    except UnicodeDecodeError:
        text = raw_bytes.decode("latin-1", "replace")
    text = text.strip()
    if not text:
        raise ValueError("The uploaded file is empty.")

    # Check Key-Value blocks first if text looks like labeled blocks
    kv_hits = len(re.findall(r"(?im)^\s*(?:telegram[_\s]*id|tg[_\s]*id|uid|user[_\s]*id)\s*[:=]\s*\d{5,20}\b", text))
    if kv_hits >= 1 and ("|" not in text.splitlines()[0] and "\t" not in text.splitlines()[0]):
        kv_records = _parse_kv_blocks(text)
        if kv_records:
            return kv_records

    sample = "\n".join(text.splitlines()[:10])
    delim = ","
    if "|" in sample and sample.splitlines()[0].count("|") >= 1:
        delim = "|"
    elif "\t" in sample and sample.splitlines()[0].count("\t") >= 1:
        delim = "\t"
    elif ";" in sample and sample.splitlines()[0].count(";") >= 1 and "," not in sample.splitlines()[0]:
        delim = ";"

    if low.endswith((".csv", ".tsv")) or delim in {"|", "\t", ";"} or ("," in sample and len(sample.splitlines()[0].split(",")) >= 2):
        reader = csv.reader(io.StringIO(text), delimiter=delim)
        rows = [[c.strip() for c in r] for r in reader if any(c.strip() for c in r)]
        records = _map_table_rows(rows)
        if records:
            return records

    records = []
    for line in text.splitlines():
        rec = _parse_free_line(line)
        if rec:
            records.append(rec)
    if not records:
        raise ValueError("No valid user details found. Include at least each user's Telegram ID.")
    return records


def restore_users_from_upload(conn, raw_bytes, filename=""):
    records = _parse_user_records(raw_bytes, filename)
    default_app = one(conn, "SELECT id FROM applications ORDER BY id LIMIT 1")
    default_app_id = int(default_app["id"]) if default_app else 1
    stamp = now()
    batch_tag = secrets.token_hex(4)

    created = 0
    updated = 0
    skipped = 0
    bal_updated = 0
    sms_updated = 0
    pay_updated = 0
    pending_refs = []
    touched_tids = []

    in_tx = False
    try:
        if not conn.in_transaction:
            conn.execute("BEGIN IMMEDIATE")
            in_tx = True

        for idx, rec in enumerate(records):
            tid = str(rec.get("telegram_id") or "").strip()
            if not re.fullmatch(r"\d{5,20}", tid):
                skipped += 1
                continue
            uname_raw = str(rec.get("username") or "").strip().lstrip("@")
            uname = re.sub(r"[^A-Za-z0-9_]", "", uname_raw)[:32] or None
            fname = str(rec.get("first_name") or "").strip()[:64] or None
            status_val = _norm_status(rec.get("status"))
            joined = str(rec.get("joined") or "").strip()[:32] or stamp

            existing = one(conn, "SELECT * FROM users WHERE telegram_id=?", (tid,))
            if existing:
                uid = int(existing["id"])
                new_uname = uname if uname is not None else existing["username"]
                new_fname = fname if fname is not None else existing["first_name"]
                new_status = status_val if status_val is not None else existing["status"]
                if new_status == "blocked" and is_admin(conn, tid):
                    new_status = "active"
                new_joined = existing["created_at"] or joined
                if (new_uname != existing["username"] or new_fname != existing["first_name"] or new_status != existing["status"]):
                    conn.execute(
                        "UPDATE users SET username=?, first_name=?, status=?, last_seen_at=? WHERE id=?",
                        (new_uname, new_fname, new_status, stamp, uid),
                    )
                updated += 1
            else:
                new_status = status_val or "active"
                if new_status == "blocked" and is_admin(conn, tid):
                    new_status = "active"
                cur = conn.execute(
                    "INSERT INTO users(telegram_id,username,first_name,status,created_at,last_seen_at) VALUES(?,?,?,?,?,?)",
                    (tid, uname, fname, new_status, joined, stamp),
                )
                uid = int(cur.lastrowid)
                created += 1

            touched_tids.append(tid)

            ref_tid = re.sub(r"\D", "", str(rec.get("referred_by") or ""))
            if re.fullmatch(r"\d{5,20}", ref_tid) and ref_tid != tid:
                pending_refs.append((uid, ref_tid))

            target_bal = _parse_money_micro(rec.get("balance"))
            target_earned = _parse_money_micro(rec.get("earned"))
            orig_bal = int(
                one(conn, "SELECT COALESCE(SUM(amount_micro),0) n FROM transactions WHERE user_id=?", (uid,))["n"]
            )
            cur_earned = int(
                one(conn, "SELECT COALESCE(SUM(amount_micro),0) n FROM transactions WHERE user_id=? AND type='earning'", (uid,))["n"]
            )
            if target_earned is not None and target_earned > cur_earned:
                add_earn = target_earned - cur_earned
                conn.execute(
                    "INSERT INTO transactions(public_id,user_id,type,amount_micro,idempotency_key,note,created_at) VALUES(?,?,?,?,?,?,?)",
                    (
                        secrets.token_hex(6).upper(),
                        uid,
                        "earning",
                        add_earn,
                        f"import-earn-{batch_tag}-{idx}-{uid}",
                        "imported balance",
                        joined,
                    ),
                )
            cur_bal = int(
                one(conn, "SELECT COALESCE(SUM(amount_micro),0) n FROM transactions WHERE user_id=?", (uid,))["n"]
            )
            if target_bal is not None and target_bal != cur_bal:
                diff = target_bal - cur_bal
                tx_type = "earning" if (diff > 0 and target_earned is None and cur_earned == 0) else "adjustment"
                conn.execute(
                    "INSERT INTO transactions(public_id,user_id,type,amount_micro,idempotency_key,note,created_at) VALUES(?,?,?,?,?,?,?)",
                    (
                        secrets.token_hex(6).upper(),
                        uid,
                        tx_type,
                        diff,
                        f"import-bal-{batch_tag}-{idx}-{uid}",
                        "imported balance",
                        stamp,
                    ),
                )
            final_bal = target_bal if target_bal is not None else int(
                one(conn, "SELECT COALESCE(SUM(amount_micro),0) n FROM transactions WHERE user_id=?", (uid,))["n"]
            )
            if final_bal != orig_bal:
                bal_updated += 1

            target_sms = _parse_int_opt(rec.get("sms"))
            if target_sms is not None:
                cur_sms = int(
                    one(conn, "SELECT COUNT(*) n FROM otp_mail WHERE user_id=?", (uid,))["n"]
                ) + int(
                    one(conn, "SELECT COALESCE(SUM(sms_count),0) n FROM sms_traffic WHERE user_id=?", (uid,))["n"]
                )
                if target_sms > cur_sms:
                    add_sms = target_sms - cur_sms
                    conn.execute(
                        "INSERT INTO sms_traffic(external_id,user_id,application_id,panel_id,sms_count,valid_count,rejected_count,rate_micro,earning_micro,traffic_date,created_at) VALUES(?,?,?,NULL,?,?,0,0,0,?,?)",
                        (
                            f"import-{batch_tag}-{idx}-{uid}",
                            uid,
                            default_app_id,
                            add_sms,
                            add_sms,
                            bd_day(),
                            joined,
                        ),
                    )
                    sms_updated += 1

            pays = _parse_pay_accounts(rec.get("pay_accounts"))
            if pays:
                for pkind, pval in pays.items():
                    conn.execute(
                        "INSERT INTO pay_accounts(user_id,kind,value,updated_at) VALUES(?,?,?,?) "
                        "ON CONFLICT(user_id,kind) DO UPDATE SET value=excluded.value, updated_at=excluded.updated_at",
                        (uid, pkind, pval, stamp),
                    )
                pay_updated += 1

        for uid, ref_tid in pending_refs:
            ref_row = one(conn, "SELECT id FROM users WHERE telegram_id=?", (ref_tid,))
            if ref_row and int(ref_row["id"]) != uid:
                conn.execute("UPDATE users SET referred_by=? WHERE id=? AND referred_by IS NULL", (int(ref_row["id"]), uid))

        if in_tx:
            conn.commit()
    except Exception:
        if in_tx and conn.in_transaction:
            conn.rollback()
        raise

    for tid in touched_tids:
        _USER_SEEN_TS.pop(tid, None)

    return {
        "parsed": len(records),
        "created": created,
        "updated": updated,
        "skipped": skipped,
        "bal_updated": bal_updated,
        "sms_updated": sms_updated,
        "pay_updated": pay_updated,
    }


def admin_user_restore_view(conn, notice="", notice_ok=True):
    totals = total_users_balance(conn)
    blocked = int(one(conn, "SELECT COUNT(*) n FROM users WHERE status='blocked'")["n"])
    lines = [
        f"{emo('sync')}  <b>USER BACKUP &amp; RESTORE</b>",
        "┈┈┈┈┈┈┈┈┈┈┈┈┈",
        f"• <b>Total Users:</b> <b>{format_count(totals['users'])}</b> (Blocked: {format_count(blocked)})",
        f"• <b>Total Balance:</b> <b>{format_usd(totals['total_micro'])}</b>",
        "",
        "<b>Export:</b> Download all user details anytime as Excel, CSV, or TXT.",
        "<b>Restore:</b> Upload any <b>.xlsx</b>, <b>.csv</b>, or <b>.txt</b> user file after a bot update to restore all accounts, balances, SMS counts, statuses &amp; wallets instantly.",
    ]
    if notice:
        icon = emo("ok") if notice_ok else emo("cross")
        lines.extend(["", f"{icon}  {esc(notice)}"])
    kb = inline([
        [btn("Upload Excel / CSV / TXT", "a:urestore_up", "success", "plus")],
        [btn("Excel (.xlsx)", "a:xusers", "primary", "chart"), btn("CSV (.csv)", "a:xuserscsv", "primary", "chart"), btn("TXT (.txt)", "a:xuserstxt", "primary", "chart")],
        [btn("← Users", "a:users", "primary", "people"), btn("← Admin", "a:home", "danger", "cross")],
    ])
    return "\n".join(lines), kb


def _restore_result_text(conn, summary, source_name):
    totals = total_users_balance(conn)
    return (
        f"{emo('ok')}  <b>USERS RESTORED SUCCESSFULLY!</b>\n"
        "┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
        f"• <b>Source:</b> <code>{esc(source_name)}</code>\n"
        f"• <b>Rows Found:</b> <b>{format_count(summary['parsed'])}</b>\n"
        f"• <b>New Users Added:</b> <b>{format_count(summary['created'])}</b>\n"
        f"• <b>Existing Updated:</b> <b>{format_count(summary['updated'])}</b>\n"
        f"• <b>Balances Restored:</b> <b>{format_count(summary['bal_updated'])}</b>\n"
        f"• <b>SMS Counts Restored:</b> <b>{format_count(summary['sms_updated'])}</b>\n"
        f"• <b>Payout Wallets:</b> <b>{format_count(summary['pay_updated'])}</b>\n"
        "┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
        f"• <b>Total Users Now:</b> <b>{format_count(totals['users'])}</b>\n"
        f"• <b>Total Balance Now:</b> <b>{format_usd(totals['total_micro'])}</b>"
    )


def _restore_done_kb():
    return inline([
        [btn("Upload Another File", "a:urestore_up", "primary", "plus"), btn("View Users", "a:users", "success", "people")],
        [btn("← Restore Menu", "a:urestore", "primary", "sync"), btn("← Admin", "a:home", "danger", "cross")],
    ])


def _backup_every_h(conn):
    raw = str(setting(conn, "backup_every_h", "6") or "6").strip()
    return int(raw) if raw in {"1", "3", "6", "12", "24"} else 6


def _backup_fmt(conn):
    raw = str(setting(conn, "backup_fmt", "xlsx") or "xlsx").strip().lower()
    return raw if raw in {"xlsx", "both", "db"} else "xlsx"


def _backup_xlsx_bytes(conn):
    rows = users_export_rows(conn)
    totals = total_users_balance(conn)
    bd_now = datetime.now(BD).strftime("%Y-%m-%d %I:%M %p BD")
    users_sheet = [_USER_HEADERS] + rows
    summary_sheet = [
        ["Metric", "Value"],
        ["Brand", setting(conn, "company", BRAND)],
        ["Total Users", totals["users"]],
        ["Total Balance", format_usd(totals["total_micro"])],
        ["Backup Time", bd_now],
    ]
    return xlsx_bytes([("Users", users_sheet), ("Summary", summary_sheet)]), len(rows), totals["total_micro"]


def admin_backup_view(conn, notice="", notice_ok=True):
    bak_on = setting(conn, "backup_on", "1") == "1"
    chat = setting(conn, "backup_chat", "").strip()
    every_h = _backup_every_h(conn)
    fmt = _backup_fmt(conn)
    fmt_labels = {"xlsx": "Excel (.xlsx)", "both": "Excel + DB", "db": "DB Only (.db)"}
    last_ok = int(setting(conn, "backup_last_ok", "0") or 0)
    if last_ok > 0:
        last_str = datetime.fromtimestamp(last_ok, tz=BD).strftime("%d %b %Y, %I:%M %p")
    else:
        last_str = "Not yet"
    has_chat = bool(re.fullmatch(r"-?\d{6,20}", chat))
    chat_display = f"<code>{esc(chat)}</code>" if has_chat else "<i>Not set</i>"
    lines = [
        f"{emo('sync')}  <b>AUTO BACKUP SETTINGS</b>",
        "┈┈┈┈┈┈┈┈┈┈┈┈┈",
        f"• <b>Status:</b> {'🟢 ON' if bak_on else '🔴 OFF'}",
        f"• <b>Format:</b> <b>{fmt_labels[fmt]}</b>",
        f"• <b>Group ID:</b> {chat_display}",
        f"• <b>Interval:</b> Every <b>{every_h}h</b>",
        f"• <b>Last Sent:</b> {esc(last_str)}",
        "",
        "<i>Add this bot as Admin to your backup group/channel, then tap Set Backup Group.</i>",
    ]
    if notice:
        icon = emo("ok") if notice_ok else emo("cross")
        lines.extend(["", f"{icon}  {esc(notice)}"])
    row_group = [btn("Set Backup Group", "a:bakchat", "primary", "link")]
    if has_chat:
        row_group.append(btn("Clear Group", "a:bakclr", "danger", "cross"))
    row_fmt = [
        btn("Excel (.xlsx)", "a:bakfmt:xlsx", "success" if fmt == "xlsx" else "primary", "ok" if fmt == "xlsx" else "chart"),
        btn("Excel + DB", "a:bakfmt:both", "success" if fmt == "both" else "primary", "ok" if fmt == "both" else "sync"),
        btn("DB Only", "a:bakfmt:db", "success" if fmt == "db" else "primary", "ok" if fmt == "db" else "wallet"),
    ]
    row_int = [
        btn(f"{h}h", f"a:baki:{h}", "success" if every_h == h else "primary", "ok" if every_h == h else "cal")
        for h in (1, 3, 6, 12, 24)
    ]
    kb = inline([
        [btn("Auto Backup  ON" if bak_on else "Auto Backup  OFF", "a:baktog", "success" if bak_on else "danger", "ok" if bak_on else "cross")],
        row_group,
        row_fmt,
        row_int,
        [btn("Backup Now", "a:baknow", "success", "sync"), btn("Download Excel", "a:xusers", "primary", "chart"), btn("Download .db", "a:bakdl", "primary", "wallet")],
        [btn("← Admin", "a:home", "danger", "cross")],
    ])
    return "\n".join(lines), kb


def _send_backup_to_chat(conn, tg, chat):
    fmt = _backup_fmt(conn)
    stamp = datetime.now(BD).strftime("%Y%m%d-%H%M")
    ok_any = False
    last_desc = "Telegram rejected sendDocument."
    if fmt in {"xlsx", "both"}:
        xblob, count, total_micro = _backup_xlsx_bytes(conn)
        caption = f"📊 SMS ZONE Auto Backup · {count} users · Balance {format_usd(total_micro)}"
        sent_x = tg.send_file(chat, f"SMS-ZONE-{stamp}-users.xlsx", xblob, caption, XLSX)
        if sent_x.get("ok"):
            ok_any = True
        else:
            last_desc = str(sent_x.get("description") or last_desc)
    if fmt in {"both", "db"}:
        try:
            blob = conn.serialize()
        except Exception:
            blob = b""
        if blob:
            sent_d = tg.send_file(chat, f"SMS-ZONE-{stamp}.db", blob, "SMS ZONE database backup", "application/octet-stream")
            if sent_d.get("ok"):
                ok_any = True
            else:
                last_desc = str(sent_d.get("description") or last_desc)
        elif fmt == "db":
            return False, "Could not serialize database."
    if ok_any:
        return True, f"Backup sent to {chat}."
    return False, f"Failed: {last_desc} (Make sure the bot is Admin in that group.)"


def run_backup_now(conn, tg):
    chat = setting(conn, "backup_chat", "").strip()
    if not re.fullmatch(r"-?\d{6,20}", chat):
        return False, "Set a Backup Group ID first."
    ok, msg = _send_backup_to_chat(conn, tg, chat)
    if ok:
        now_ts = int(time.time())
        set_setting(conn, "backup_last_ok", str(now_ts))
        set_setting(conn, "backup_last", str(now_ts + _backup_every_h(conn) * 3600))
        return True, msg
    return False, msg


_REC_SKIP_SETTINGS = {
    "bc_queue", "bc_from", "bc_mid", "bc_body", "bc_ok", "bc_fail", "bc_total", "bc_admin",
    "auto_queue", "auto_last", "backup_last", "backup_last_ok", "rec_last", "rec_last_ok",
    "used_fill",
}


def _rec_every_h(conn):
    raw = str(setting(conn, "rec_every_h", "1") or "1").strip()
    return int(raw) if raw in {"1", "3", "6", "12", "24"} else 1


def build_recovery_payload(conn):
    settings_map = {}
    for row in conn.execute("SELECT key, value FROM settings ORDER BY key"):
        k = str(row["key"] or "")
        if k in _REC_SKIP_SETTINGS or k.startswith(("gap:", "cc:", "dry:", "dry_from:", "appkey:")):
            continue
        settings_map[k] = str(row["value"] or "")
    panels = []
    for p in conn.execute("SELECT id, name, kind, base_url, username, secret, is_enabled, last_status, created_at FROM panels ORDER BY id"):
        panels.append({
            "name": p["name"],
            "kind": p["kind"],
            "base_url": p["base_url"] or "",
            "username": p["username"] or "",
            "secret": p["secret"] or "",
            "is_enabled": int(p["is_enabled"] or 0),
            "last_status": p["last_status"] or "saved",
            "created_at": p["created_at"] or now(),
        })
    menu = load_menu(conn)
    applications = []
    for a in conn.execute("SELECT id, name, slug, rate_micro, is_active, sort_order, icon FROM applications ORDER BY sort_order, id"):
        applications.append({
            "name": a["name"],
            "slug": a["slug"],
            "rate_micro": int(a["rate_micro"] or 0),
            "is_active": int(a["is_active"] or 0),
            "sort_order": int(a["sort_order"] or 0),
            "icon": a["icon"] or "",
        })
    countries = []
    for c in conn.execute(
        """
        SELECT c.name, c.dial, c.prefix, c.rate_micro, COALESCE(c.draw_count,1) draw_count,
               c.is_active, c.show_cc, c.icon, a.slug app_slug, a.name app_name
        FROM countries c
        JOIN applications a ON a.id=c.application_id
        ORDER BY c.id
        """
    ):
        countries.append({
            "app_slug": c["app_slug"],
            "app_name": c["app_name"],
            "name": c["name"],
            "dial": c["dial"] or "",
            "prefix": c["prefix"] or "",
            "rate_micro": int(c["rate_micro"] or 0),
            "draw_count": int(c["draw_count"] or 1),
            "is_active": int(c["is_active"] or 0),
            "show_cc": int(c["show_cc"] or 1),
            "icon": c["icon"] or "",
        })
    number_files = []
    for nf in conn.execute(
        """
        SELECT a.slug app_slug, a.name app_name,
               COALESCE(c.name,'') country_name,
               COALESCE(n.source_file,'') source_file,
               COUNT(*) total,
               SUM(CASE WHEN n.is_active=1 AND n.held=0 THEN 1 ELSE 0 END) active_n,
               SUM(CASE WHEN n.held=1 THEN 1 ELSE 0 END) held_n,
               SUM(CASE WHEN COALESCE(n.used_at,'')!='' THEN 1 ELSE 0 END) used_n
        FROM numbers n
        JOIN applications a ON a.id=n.application_id
        LEFT JOIN countries c ON c.id=n.country_id
        GROUP BY a.slug, c.name, COALESCE(n.source_file,'')
        ORDER BY total DESC
        """
    ):
        number_files.append({
            "app_slug": nf["app_slug"],
            "app_name": nf["app_name"],
            "country_name": nf["country_name"],
            "source_file": nf["source_file"] or f"{nf['app_name']} / {nf['country_name'] or 'Default'}",
            "total": int(nf["total"] or 0),
            "active": int(nf["active_n"] or 0),
            "held": int(nf["held_n"] or 0),
            "used": int(nf["used_n"] or 0),
        })
    numbers = []
    for n in conn.execute(
        """
        SELECT a.slug app_slug, COALESCE(c.name,'') country_name, COALESCE(c.dial,'') dial, COALESCE(c.prefix,'') prefix,
               n.phone, n.is_active, n.held, COALESCE(n.used_at,'') used_at, COALESCE(n.source_file,'') source_file, n.created_at
        FROM numbers n
        JOIN applications a ON a.id=n.application_id
        LEFT JOIN countries c ON c.id=n.country_id
        ORDER BY n.id
        """
    ):
        numbers.append({
            "app_slug": n["app_slug"],
            "country_name": n["country_name"],
            "dial": n["dial"],
            "prefix": n["prefix"],
            "phone": n["phone"],
            "is_active": int(n["is_active"] or 0),
            "held": int(n["held"] or 0),
            "used_at": n["used_at"],
            "source_file": n["source_file"],
            "created_at": n["created_at"],
        })
    schedules = []
    for sc in conn.execute(
        """
        SELECT a.slug app_slug, c.name country_name, COALESCE(c.dial,'') dial, COALESCE(c.prefix,'') prefix,
               s.kind, s.run_at, s.status, s.note, s.created_at
        FROM schedules s
        JOIN countries c ON c.id=s.country_id
        JOIN applications a ON a.id=c.application_id
        ORDER BY s.id
        """
    ):
        schedules.append({
            "app_slug": sc["app_slug"],
            "country_name": sc["country_name"],
            "dial": sc["dial"],
            "prefix": sc["prefix"],
            "kind": sc["kind"],
            "run_at": sc["run_at"],
            "status": sc["status"],
            "note": sc["note"],
            "created_at": sc["created_at"],
        })
    users = []
    for u in conn.execute(
        """
        SELECT u.telegram_id, u.username, u.first_name, u.status, u.created_at, u.last_seen_at,
               r.telegram_id ref_tid
        FROM users u
        LEFT JOIN users r ON r.id=u.referred_by
        ORDER BY u.id
        """
    ):
        users.append({
            "telegram_id": str(u["telegram_id"]),
            "username": u["username"] or "",
            "first_name": u["first_name"] or "",
            "status": u["status"] or "active",
            "referred_by_tid": str(u["ref_tid"] or ""),
            "created_at": u["created_at"] or now(),
            "last_seen_at": u["last_seen_at"] or now(),
        })
    pay_accounts = []
    for pa in conn.execute(
        "SELECT u.telegram_id, p.kind, p.value, p.updated_at FROM pay_accounts p JOIN users u ON u.id=p.user_id ORDER BY p.user_id, p.kind"
    ):
        pay_accounts.append({
            "telegram_id": str(pa["telegram_id"]),
            "kind": pa["kind"],
            "value": pa["value"],
            "updated_at": pa["updated_at"],
        })
    transactions = []
    for tx in conn.execute(
        "SELECT u.telegram_id, t.public_id, t.type, t.amount_micro, t.idempotency_key, t.note, t.created_at FROM transactions t JOIN users u ON u.id=t.user_id ORDER BY t.id ASC"
    ):
        transactions.append({
            "telegram_id": str(tx["telegram_id"]),
            "public_id": tx["public_id"],
            "type": tx["type"],
            "amount_micro": int(tx["amount_micro"] or 0),
            "idempotency_key": tx["idempotency_key"],
            "note": tx["note"] or "",
            "created_at": tx["created_at"],
        })
    payouts = []
    for po in conn.execute(
        "SELECT u.telegram_id, p.public_id, p.amount_micro, p.method, p.address, p.status, p.idempotency_key, p.admin_note, p.payment_ref, p.requested_at FROM payouts p JOIN users u ON u.id=p.user_id ORDER BY p.id ASC"
    ):
        payouts.append({
            "telegram_id": str(po["telegram_id"]),
            "public_id": po["public_id"],
            "amount_micro": int(po["amount_micro"] or 0),
            "method": po["method"],
            "address": po["address"],
            "status": po["status"],
            "idempotency_key": po["idempotency_key"],
            "admin_note": po["admin_note"] or "",
            "payment_ref": po["payment_ref"] or "",
            "requested_at": po["requested_at"],
        })
    otp_log = []
    for ol in conn.execute(
        "SELECT u.telegram_id, l.app_name, l.country_name, l.phone, COALESCE(l.source_file,'') source_file, l.created_at FROM otp_log l JOIN users u ON u.id=l.user_id ORDER BY l.id"
    ):
        otp_log.append({
            "telegram_id": str(ol["telegram_id"]),
            "app_name": ol["app_name"],
            "country_name": ol["country_name"],
            "phone": ol["phone"],
            "source_file": ol["source_file"],
            "created_at": ol["created_at"],
        })
    otp_hold = []
    for oh in conn.execute(
        "SELECT h.phone, h.telegram_id, h.app_name, h.country_name, h.dial, COALESCE(h.source_file,'') source_file, h.created_at, COALESCE(h.released_at,'') released_at FROM otp_hold h"
    ):
        otp_hold.append({
            "phone": oh["phone"],
            "telegram_id": str(oh["telegram_id"]),
            "app_name": oh["app_name"],
            "country_name": oh["country_name"],
            "dial": oh["dial"],
            "source_file": oh["source_file"],
            "created_at": oh["created_at"],
            "released_at": oh["released_at"],
        })
    otp_mail = []
    for om in conn.execute(
        "SELECT u.telegram_id, m.phone, m.otp, m.service, COALESCE(m.country_name,'') country_name, COALESCE(m.source_file,'') source_file, m.body, m.created_at FROM otp_mail m JOIN users u ON u.id=m.user_id ORDER BY m.id"
    ):
        otp_mail.append({
            "telegram_id": str(om["telegram_id"]),
            "phone": om["phone"],
            "otp": om["otp"],
            "service": om["service"],
            "country_name": om["country_name"],
            "source_file": om["source_file"],
            "body": om["body"],
            "created_at": om["created_at"],
        })
    admins = []
    for ad in conn.execute("SELECT telegram_id, name, role, is_active, created_at FROM admins ORDER BY id"):
        admins.append({
            "telegram_id": str(ad["telegram_id"]),
            "name": ad["name"] or "Admin",
            "role": ad["role"] or "admin",
            "is_active": int(ad["is_active"] or 1),
            "created_at": ad["created_at"] or now(),
        })
    return {
        "format": "sms_zone_recovery_v2",
        "exported_at": now(),
        "exported_bd": datetime.now(BD).strftime("%Y-%m-%d %I:%M %p BD"),
        "brand": setting(conn, "company", BRAND),
        "settings": settings_map,
        "menu": menu,
        "panels": panels,
        "applications": applications,
        "countries": countries,
        "number_files": number_files,
        "numbers": numbers,
        "schedules": schedules,
        "users": users,
        "pay_accounts": pay_accounts,
        "transactions": transactions,
        "payouts": payouts,
        "otp_log": otp_log,
        "otp_hold": otp_hold,
        "otp_mail": otp_mail,
        "admins": admins,
    }


def build_recovery_file_bytes(conn):
    payload = build_recovery_payload(conn)
    stamp = datetime.now(BD).strftime("%Y%m%d-%H%M")
    blob = json.dumps(payload, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    summary = {
        "panels": len(payload["panels"]),
        "menu": len(payload["menu"]),
        "apps": len(payload["applications"]),
        "countries": len(payload["countries"]),
        "number_files": len(payload["number_files"]),
        "numbers": len(payload["numbers"]),
        "users": len(payload["users"]),
        "otp_mail": len(payload["otp_mail"]),
        "payouts": len(payload["payouts"]),
        "settings": len(payload["settings"]),
        "admins": len(payload["admins"]),
    }
    return f"SMS-ZONE-recovery-{stamp}.json", blob, summary


def restore_recovery_payload(conn, raw_bytes):
    try:
        data = json.loads((raw_bytes or b"").decode("utf-8", "strict"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ValueError("Invalid Recovery JSON file.") from exc
    if not isinstance(data, dict) or (
        data.get("format") not in {"sms_zone_recovery_v1", "sms_zone_recovery_v2"}
        and not any(k in data for k in ("settings", "panels", "menu", "applications", "numbers", "users"))
    ):
        raise ValueError("This is not a valid SMS ZONE Recovery File.")
    settings_map = data.get("settings") if isinstance(data.get("settings"), dict) else {}
    menu = data.get("menu") if isinstance(data.get("menu"), list) else []
    panels = data.get("panels") if isinstance(data.get("panels"), list) else []
    applications = data.get("applications") if isinstance(data.get("applications"), list) else []
    countries = data.get("countries") if isinstance(data.get("countries"), list) else []
    numbers = data.get("numbers") if isinstance(data.get("numbers"), list) else []
    schedules = data.get("schedules") if isinstance(data.get("schedules"), list) else []
    users = data.get("users") if isinstance(data.get("users"), list) else []
    pay_accounts = data.get("pay_accounts") if isinstance(data.get("pay_accounts"), list) else []
    transactions = data.get("transactions") if isinstance(data.get("transactions"), list) else []
    payouts = data.get("payouts") if isinstance(data.get("payouts"), list) else []
    otp_log = data.get("otp_log") if isinstance(data.get("otp_log"), list) else []
    otp_hold = data.get("otp_hold") if isinstance(data.get("otp_hold"), list) else []
    otp_mail = data.get("otp_mail") if isinstance(data.get("otp_mail"), list) else []
    admins = data.get("admins") if isinstance(data.get("admins"), list) else []

    s_cnt = p_cnt = m_cnt = a_cnt = c_cnt = n_cnt = u_cnt = om_cnt = po_cnt = ad_cnt = 0
    in_tx = not conn.in_transaction
    if in_tx:
        conn.execute("BEGIN")
    try:
        for k, v in settings_map.items():
            ks = str(k or "").strip()
            if not ks or ks in _REC_SKIP_SETTINGS:
                continue
            conn.execute(
                "INSERT INTO settings(key,value) VALUES(?,?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",
                (ks, str(v if v is not None else "")),
            )
            s_cnt += 1
        if menu:
            save_menu(conn, menu)
            m_cnt = len(load_menu(conn))
        if "panels" in data:
            conn.execute("DELETE FROM panels")
            for p in panels:
                if not isinstance(p, dict) or not str(p.get("name") or "").strip():
                    continue
                conn.execute(
                    "INSERT INTO panels(name,kind,base_url,username,secret,is_enabled,last_status,created_at) VALUES(?,?,?,?,?,?,?,?)",
                    (
                        str(p.get("name") or "")[:80],
                        str(p.get("kind") or "api_token"),
                        (str(p.get("base_url") or "").strip() or None),
                        (str(p.get("username") or "").strip() or None),
                        str(p.get("secret") or ""),
                        1 if int(p.get("is_enabled", 1) or 0) else 0,
                        str(p.get("last_status") or "saved"),
                        str(p.get("created_at") or now()),
                    ),
                )
                p_cnt += 1
        app_id_by_slug = {}
        for a in applications:
            if not isinstance(a, dict) or not str(a.get("slug") or "").strip():
                continue
            slug = str(a["slug"]).strip()
            aname = str(a.get("name") or slug).strip()[:40]
            conn.execute(
                """
                INSERT INTO applications(name,slug,rate_micro,is_active,sort_order,icon)
                VALUES(?,?,?,?,?,?)
                ON CONFLICT(slug) DO UPDATE SET
                  name=excluded.name,
                  rate_micro=excluded.rate_micro,
                  is_active=excluded.is_active,
                  sort_order=excluded.sort_order,
                  icon=excluded.icon
                """,
                (
                    aname,
                    slug,
                    int(a.get("rate_micro") or 0),
                    1 if int(a.get("is_active", 1) or 0) else 0,
                    int(a.get("sort_order") or 0),
                    str(a.get("icon") or ""),
                ),
            )
            row = one(conn, "SELECT id FROM applications WHERE slug=?", (slug,))
            if row:
                app_id_by_slug[slug] = int(row["id"])
                a_cnt += 1
        country_id_map = {}
        for c in countries:
            if not isinstance(c, dict) or not str(c.get("name") or "").strip():
                continue
            slug = str(c.get("app_slug") or "").strip()
            app_id = app_id_by_slug.get(slug)
            if not app_id and slug:
                row = one(conn, "SELECT id FROM applications WHERE slug=?", (slug,))
                if not row:
                    app = add_application(conn, str(c.get("app_name") or slug), int(c.get("rate_micro") or 0))
                    app_id = int(app["id"])
                else:
                    app_id = int(row["id"])
                app_id_by_slug[slug] = app_id
            if not app_id:
                continue
            cname = str(c["name"]).strip()[:40]
            cdial = str(c.get("dial") or "").strip()
            cpfx = str(c.get("prefix") or "").strip()
            existing = one(
                conn,
                "SELECT id FROM countries WHERE application_id=? AND lower(name)=lower(?) AND dial=? AND prefix=?",
                (app_id, cname, cdial, cpfx),
            )
            if existing:
                cid_val = int(existing["id"])
                conn.execute(
                    "UPDATE countries SET rate_micro=?, draw_count=?, is_active=?, show_cc=?, icon=? WHERE id=?",
                    (
                        int(c.get("rate_micro") or 0),
                        max(1, int(c.get("draw_count") or 1)),
                        1 if int(c.get("is_active", 1) or 0) else 0,
                        1 if int(c.get("show_cc", 1) or 0) else 0,
                        str(c.get("icon") or ""),
                        cid_val,
                    ),
                )
            else:
                cur_c = conn.execute(
                    "INSERT INTO countries(application_id,name,dial,prefix,rate_micro,draw_count,is_active,show_cc,icon,created_at) VALUES(?,?,?,?,?,?,?,?,?,?)",
                    (
                        app_id,
                        cname,
                        cdial,
                        cpfx,
                        int(c.get("rate_micro") or 0),
                        max(1, int(c.get("draw_count") or 1)),
                        1 if int(c.get("is_active", 1) or 0) else 0,
                        1 if int(c.get("show_cc", 1) or 0) else 0,
                        str(c.get("icon") or ""),
                        now(),
                    ),
                )
                cid_val = int(cur_c.lastrowid)
            country_id_map[(slug, cname.lower(), cdial, cpfx)] = cid_val
            country_id_map.setdefault((slug, cname.lower()), cid_val)
            app_nm_k = str(c.get("app_name") or "").strip().lower()
            if app_nm_k:
                country_id_map.setdefault(("name:" + app_nm_k, cname.lower()), cid_val)
            country_id_map.setdefault(("", cname.lower()), cid_val)
            c_cnt += 1
        for n in numbers:
            if not isinstance(n, dict) or not str(n.get("phone") or "").strip():
                continue
            slug = str(n.get("app_slug") or "").strip()
            app_id = app_id_by_slug.get(slug)
            if not app_id and slug:
                row = one(conn, "SELECT id FROM applications WHERE slug=?", (slug,))
                if row:
                    app_id = int(row["id"])
                    app_id_by_slug[slug] = app_id
            if not app_id:
                continue
            cname = str(n.get("country_name") or "").strip()
            cdial = str(n.get("dial") or "").strip()
            cpfx = str(n.get("prefix") or "").strip()
            cid_val = (
                country_id_map.get((slug, cname.lower(), cdial, cpfx))
                or country_id_map.get((slug, cname.lower()))
            )
            if not cid_val and cname:
                crow = one(conn, "SELECT id FROM countries WHERE application_id=? AND lower(name)=lower(?)", (app_id, cname))
                if crow:
                    cid_val = int(crow["id"])
                    country_id_map[(slug, cname.lower())] = cid_val
            conn.execute(
                """
                INSERT INTO numbers(application_id,country_id,phone,is_active,held,used_at,source_file,created_at)
                VALUES(?,?,?,?,?,?,?,?)
                ON CONFLICT(application_id,phone) DO UPDATE SET
                  country_id=COALESCE(excluded.country_id, numbers.country_id),
                  is_active=excluded.is_active,
                  held=excluded.held,
                  used_at=excluded.used_at,
                  source_file=CASE WHEN excluded.source_file!='' THEN excluded.source_file ELSE numbers.source_file END
                """,
                (
                    app_id,
                    cid_val,
                    str(n["phone"]).strip(),
                    1 if int(n.get("is_active", 1) or 0) else 0,
                    1 if int(n.get("held", 0) or 0) else 0,
                    str(n.get("used_at") or ""),
                    str(n.get("source_file") or "")[:120],
                    str(n.get("created_at") or now()),
                ),
            )
            n_cnt += 1
        for sc in schedules:
            if not isinstance(sc, dict):
                continue
            slug = str(sc.get("app_slug") or "").strip()
            cname = str(sc.get("country_name") or "").strip().lower()
            cid_val = country_id_map.get((slug, cname, str(sc.get("dial") or ""), str(sc.get("prefix") or ""))) or country_id_map.get((slug, cname))
            if not cid_val:
                continue
            if not one(conn, "SELECT id FROM schedules WHERE country_id=? AND kind=? AND run_at=?", (cid_val, str(sc.get("kind") or ""), str(sc.get("run_at") or ""))):
                conn.execute(
                    "INSERT INTO schedules(country_id,kind,run_at,status,note,created_at) VALUES(?,?,?,?,?,?)",
                    (cid_val, str(sc.get("kind") or "publish"), str(sc.get("run_at") or now()), str(sc.get("status") or "pending"), str(sc.get("note") or ""), str(sc.get("created_at") or now())),
                )
        user_id_by_tid = {}
        pending_refs = []
        for u in users:
            if not isinstance(u, dict) or not str(u.get("telegram_id") or "").isdigit():
                continue
            utid = str(u["telegram_id"]).strip()
            st_val = str(u.get("status") or "active")
            if st_val not in {"active", "blocked"}:
                st_val = "active"
            conn.execute(
                """
                INSERT INTO users(telegram_id,username,first_name,status,created_at,last_seen_at)
                VALUES(?,?,?,?,?,?)
                ON CONFLICT(telegram_id) DO UPDATE SET
                  username=CASE WHEN COALESCE(excluded.username,'')!='' THEN excluded.username ELSE users.username END,
                  first_name=CASE WHEN COALESCE(excluded.first_name,'')!='' THEN excluded.first_name ELSE users.first_name END,
                  status=excluded.status
                """,
                (utid, (str(u.get("username") or "").strip() or None), (str(u.get("first_name") or "").strip() or None), st_val, str(u.get("created_at") or now()), str(u.get("last_seen_at") or now())),
            )
            urow = one(conn, "SELECT id FROM users WHERE telegram_id=?", (utid,))
            if urow:
                uid_val = int(urow["id"])
                user_id_by_tid[utid] = uid_val
                rtid = str(u.get("referred_by_tid") or "").strip()
                if rtid.isdigit() and rtid != utid:
                    pending_refs.append((uid_val, rtid))
                u_cnt += 1
        for uid_val, rtid in pending_refs:
            ref_uid = user_id_by_tid.get(rtid)
            if not ref_uid:
                rrow = one(conn, "SELECT id FROM users WHERE telegram_id=?", (rtid,))
                ref_uid = int(rrow["id"]) if rrow else None
            if ref_uid and ref_uid != uid_val:
                conn.execute("UPDATE users SET referred_by=? WHERE id=? AND referred_by IS NULL", (ref_uid, uid_val))
        for pa in pay_accounts:
            if not isinstance(pa, dict):
                continue
            uid_val = user_id_by_tid.get(str(pa.get("telegram_id") or ""))
            if not uid_val:
                continue
            conn.execute(
                "INSERT INTO pay_accounts(user_id,kind,value,updated_at) VALUES(?,?,?,?) ON CONFLICT(user_id,kind) DO UPDATE SET value=excluded.value, updated_at=excluded.updated_at",
                (uid_val, str(pa.get("kind") or ""), str(pa.get("value") or ""), str(pa.get("updated_at") or now())),
            )
        for tx in transactions:
            if not isinstance(tx, dict):
                continue
            uid_val = user_id_by_tid.get(str(tx.get("telegram_id") or ""))
            ikey = str(tx.get("idempotency_key") or "").strip()
            if not uid_val or not ikey:
                continue
            if one(conn, "SELECT id FROM transactions WHERE idempotency_key=?", (ikey,)):
                continue
            pub = str(tx.get("public_id") or secrets.token_hex(6).upper())
            if one(conn, "SELECT id FROM transactions WHERE public_id=?", (pub,)):
                pub = secrets.token_hex(6).upper()
            conn.execute(
                "INSERT INTO transactions(public_id,user_id,type,amount_micro,idempotency_key,note,created_at) VALUES(?,?,?,?,?,?,?)",
                (pub, uid_val, str(tx.get("type") or "adjustment"), int(tx.get("amount_micro") or 0), ikey, str(tx.get("note") or ""), str(tx.get("created_at") or now())),
            )
        for po in payouts:
            if not isinstance(po, dict):
                continue
            uid_val = user_id_by_tid.get(str(po.get("telegram_id") or ""))
            ikey = str(po.get("idempotency_key") or "").strip()
            if not uid_val or not ikey:
                continue
            if one(conn, "SELECT id FROM payouts WHERE idempotency_key=?", (ikey,)):
                continue
            pub = str(po.get("public_id") or secrets.token_hex(6).upper())
            if one(conn, "SELECT id FROM payouts WHERE public_id=?", (pub,)):
                pub = f"REC-{secrets.token_hex(4).upper()}"
            conn.execute(
                "INSERT INTO payouts(public_id,user_id,amount_micro,method,address,status,idempotency_key,admin_note,payment_ref,requested_at) VALUES(?,?,?,?,?,?,?,?,?,?)",
                (pub, uid_val, int(po.get("amount_micro") or 0), str(po.get("method") or ""), str(po.get("address") or ""), str(po.get("status") or "pending"), ikey, str(po.get("admin_note") or ""), str(po.get("payment_ref") or ""), str(po.get("requested_at") or now())),
            )
            po_cnt += 1
        for ol in otp_log:
            if not isinstance(ol, dict):
                continue
            uid_val = user_id_by_tid.get(str(ol.get("telegram_id") or ""))
            if not uid_val:
                continue
            ph = str(ol.get("phone") or "").strip()
            ca = str(ol.get("created_at") or now())
            if not one(conn, "SELECT id FROM otp_log WHERE user_id=? AND phone=? AND created_at=?", (uid_val, ph, ca)):
                conn.execute(
                    "INSERT INTO otp_log(user_id,app_name,country_name,phone,source_file,created_at) VALUES(?,?,?,?,?,?)",
                    (uid_val, str(ol.get("app_name") or ""), str(ol.get("country_name") or ""), ph, str(ol.get("source_file") or "")[:120], ca),
                )
        for oh in otp_hold:
            if not isinstance(oh, dict) or not str(oh.get("phone") or "").strip():
                continue
            utid = str(oh.get("telegram_id") or "")
            uid_val = user_id_by_tid.get(utid)
            if not uid_val:
                continue
            cid_val = (
                country_id_map.get(("name:" + str(oh.get("app_name") or "").strip().lower(), str(oh.get("country_name") or "").strip().lower()))
                or country_id_map.get(("", str(oh.get("country_name") or "").strip().lower()))
            )
            conn.execute(
                """
                INSERT INTO otp_hold(phone,user_id,telegram_id,app_name,country_name,country_id,dial,source_file,created_at,released_at)
                VALUES(?,?,?,?,?,?,?,?,?,?)
                ON CONFLICT(phone) DO UPDATE SET
                  user_id=excluded.user_id, telegram_id=excluded.telegram_id, app_name=excluded.app_name,
                  country_name=excluded.country_name, dial=excluded.dial, source_file=excluded.source_file,
                  created_at=excluded.created_at, released_at=excluded.released_at
                """,
                (str(oh["phone"]).strip(), uid_val, utid, str(oh.get("app_name") or ""), str(oh.get("country_name") or ""), cid_val, str(oh.get("dial") or ""), str(oh.get("source_file") or "")[:120], str(oh.get("created_at") or now()), str(oh.get("released_at") or "")),
            )
        for om in otp_mail:
            if not isinstance(om, dict):
                continue
            uid_val = user_id_by_tid.get(str(om.get("telegram_id") or ""))
            if not uid_val:
                continue
            ph = str(om.get("phone") or "").strip()
            code = str(om.get("otp") or "").strip()
            ca = str(om.get("created_at") or now())
            if not one(conn, "SELECT id FROM otp_mail WHERE user_id=? AND phone=? AND otp=? AND created_at=?", (uid_val, ph, code, ca)):
                conn.execute(
                    "INSERT INTO otp_mail(user_id,phone,otp,service,country_name,source_file,body,created_at) VALUES(?,?,?,?,?,?,?,?)",
                    (uid_val, ph, code, str(om.get("service") or "OTP")[:40], str(om.get("country_name") or "")[:60], str(om.get("source_file") or "")[:120], str(om.get("body") or "")[:500], ca),
                )
                om_cnt += 1
        for ad in admins:
            if not isinstance(ad, dict) or not str(ad.get("telegram_id") or "").isdigit():
                continue
            conn.execute(
                """
                INSERT INTO admins(telegram_id,name,role,is_active,created_at)
                VALUES(?,?,?,?,?)
                ON CONFLICT(telegram_id) DO UPDATE SET
                  name=excluded.name,
                  role=excluded.role,
                  is_active=excluded.is_active
                """,
                (
                    str(ad["telegram_id"]),
                    str(ad.get("name") or "Admin")[:80],
                    str(ad.get("role") or "admin")[:20],
                    1 if int(ad.get("is_active", 1) or 0) else 0,
                    str(ad.get("created_at") or now()),
                ),
            )
            ad_cnt += 1
        if in_tx:
            conn.commit()
    except Exception:
        if in_tx and conn.in_transaction:
            conn.rollback()
        raise
    _drop_stock_cache()
    _drop_join_cache()
    return {
        "settings": s_cnt,
        "menu": m_cnt,
        "panels": p_cnt,
        "apps": a_cnt,
        "countries": c_cnt,
        "numbers": n_cnt,
        "users": u_cnt,
        "otp_mail": om_cnt,
        "payouts": po_cnt,
        "admins": ad_cnt,
    }


def _recovery_restore_text(summary, source_name):
    return (
        f"{emo('ok')}  <b>FULL BOT RECOVERY RESTORED!</b>\n"
        "┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
        f"• <b>Source:</b> <code>{esc(source_name)}</code>\n"
        f"• <b>Panels Restored:</b> <b>{format_count(summary['panels'])}</b>\n"
        f"• <b>Menu Buttons &amp; Emojis:</b> <b>{format_count(summary['menu'])}</b>\n"
        f"• <b>Services &amp; Countries:</b> <b>{format_count(summary['apps'])}</b> / <b>{format_count(summary['countries'])}</b>\n"
        f"• <b>Numbers &amp; Files Restored:</b> <b>{format_count(summary.get('numbers', 0))}</b>\n"
        f"• <b>Users &amp; Balances Restored:</b> <b>{format_count(summary.get('users', 0))}</b>\n"
        f"• <b>OTP Logs &amp; Payouts:</b> <b>{format_count(summary.get('otp_mail', 0))}</b> / <b>{format_count(summary.get('payouts', 0))}</b>\n"
        f"• <b>Settings &amp; Admins:</b> <b>{format_count(summary['settings'])}</b> / <b>{format_count(summary['admins'])}</b>"
    )


def _recovery_done_kb():
    return inline([
        [btn("Recovery Mood", "a:rec", "primary", "gear"), btn("Panels", "a:panels", "success", "link")],
        [btn("Numbers", "a:numbers", "primary", "sim"), btn("User OTP Logs", "a:otplogs", "primary", "mail")],
        [btn("← Admin", "a:home", "danger", "cross")],
    ])


def admin_recovery_view(conn, notice="", notice_ok=True):
    rec_on = setting(conn, "rec_on", "1") == "1"
    chat = setting(conn, "rec_chat", "").strip()
    title = setting(conn, "rec_chat_title", "").strip()
    every_h = _rec_every_h(conn)
    last_ok = int(setting(conn, "rec_last_ok", "0") or 0)
    last_str = datetime.fromtimestamp(last_ok, tz=BD).strftime("%d %b %Y, %I:%M %p") if last_ok > 0 else "Not yet"
    has_chat = bool(re.fullmatch(r"-?\d{6,20}", chat))
    panels_n = int(one(conn, "SELECT COUNT(*) n FROM panels")["n"])
    apps_n = int(one(conn, "SELECT COUNT(*) n FROM applications")["n"])
    cty_n = int(one(conn, "SELECT COUNT(*) n FROM countries")["n"])
    num_total = int(one(conn, "SELECT COUNT(*) n FROM numbers")["n"])
    num_active = int(one(conn, f"SELECT COUNT(*) n FROM numbers WHERE {_fresh_clause('numbers')}", (_used_cutoff(),))["n"])
    files_n = int(one(conn, "SELECT COUNT(*) n FROM (SELECT 1 FROM numbers GROUP BY application_id, country_id, COALESCE(source_file,''))")["n"])
    users_n = int(one(conn, "SELECT COUNT(*) n FROM users")["n"])
    otp_n = int(one(conn, "SELECT COUNT(*) n FROM otp_mail")["n"])
    menu_n = len(load_menu(conn))
    grp_name_disp = esc(title) if title else "<i>Not set</i>"
    grp_id_disp = f"<code>{esc(chat)}</code>" if has_chat else "<i>Not set</i>"
    lines = [
        f"{emo('gear')}  <b>BOT RECOVERY MOOD (FULL)</b>",
        "┈┈┈┈┈┈┈┈┈┈┈┈┈",
        f"• <b>Auto Recovery:</b> {'🟢 ON' if rec_on else '🔴 OFF'} (Every <b>{every_h}h</b>)",
        f"• <b>Group Name:</b> {grp_name_disp}",
        f"• <b>Group Chat ID:</b> {grp_id_disp}",
        f"• <b>Last Sent:</b> {esc(last_str)}",
        f"• <b>Panels &amp; Buttons:</b> <b>{panels_n}</b> Panels · <b>{menu_n}</b> Buttons/Emojis",
        f"• <b>Services &amp; Countries:</b> <b>{apps_n}</b> Services · <b>{cty_n}</b> Countries",
        f"• <b>Numbers &amp; Files:</b> <b>{format_count(num_total)}</b> Total (<b>{format_count(num_active)}</b> Fresh) · <b>{files_n}</b> Files",
        f"• <b>Users &amp; OTP Logs:</b> <b>{format_count(users_n)}</b> Users · <b>{format_count(otp_n)}</b> OTPs",
        "",
        "<i>Every interval, the bot sends ONE full Recovery JSON (panels, buttons, emojis, services, countries, all number files, users, balances &amp; OTP logs) to your Recovery Group.</i>",
    ]
    if notice:
        icon = emo("ok") if notice_ok else emo("cross")
        lines.extend(["", f"{icon}  {esc(notice)}"])
    row_int = [
        btn(f"{h}h", f"a:reci:{h}", "success" if every_h == h else "primary", "ok" if every_h == h else "cal")
        for h in (1, 3, 6, 12, 24)
    ]
    rows = [
        [btn("Recovery Mood  ON" if rec_on else "Recovery Mood  OFF", "a:rectog", "success" if rec_on else "danger", "ok" if rec_on else "cross")],
        [btn("Set Group Chat ID", "a:recchat", "primary", "link"), btn("Set Group Name", "a:recname", "primary", "pen")],
    ]
    if has_chat or title:
        rows.append([btn("Clear Recovery Group", "a:recclr", "danger", "cross")])
    rows.extend([
        row_int,
        [btn("Backup Recovery Now", "a:recnow", "success", "sync"), btn("Download File", "a:recdl", "primary", "chart")],
        [btn("Restore from Recovery File", "a:recrest", "success", "plus")],
        [btn("← Admin", "a:home", "danger", "cross")],
    ])
    return "\n".join(lines), inline(rows)


def _send_recovery_to_chat(conn, tg, chat):
    fname, blob, summary = build_recovery_file_bytes(conn)
    caption = (
        f"🛠 SMS ZONE Full Recovery · Panels: {summary['panels']} · "
        f"Countries: {summary['countries']} · Numbers: {summary['numbers']} ({summary['number_files']} files) · "
        f"Users: {summary['users']} · OTPs: {summary['otp_mail']}"
    )
    sent = tg.send_file(chat, fname, blob, caption, "application/json")
    if sent.get("ok"):
        return True, f"Full Recovery file sent to {chat}."
    return False, f"Failed: {sent.get('description') or 'Telegram rejected sendDocument.'} (Make sure the bot is Admin in that group.)"


def run_recovery_now(conn, tg):
    chat = setting(conn, "rec_chat", "").strip()
    if not re.fullmatch(r"-?\d{6,20}", chat):
        return False, "Set a Recovery Group Chat ID first."
    ok, msg = _send_recovery_to_chat(conn, tg, chat)
    if ok:
        now_ts = int(time.time())
        set_setting(conn, "rec_last_ok", str(now_ts))
        set_setting(conn, "rec_last", str(now_ts + _rec_every_h(conn) * 3600))
        return True, msg
    return False, msg


def maybe_recovery(conn, tg):
    if setting(conn, "rec_on", "1") != "1":
        return
    chat = setting(conn, "rec_chat", "").strip()
    if not re.fullmatch(r"-?\d{6,20}", chat):
        return
    last = int(setting(conn, "rec_last", "0") or 0)
    now_ts = int(time.time())
    if now_ts < last:
        return
    ok, _msg = _send_recovery_to_chat(conn, tg, chat)
    if ok:
        set_setting(conn, "rec_last_ok", str(now_ts))
        set_setting(conn, "rec_last", str(now_ts + _rec_every_h(conn) * 3600))
        return
    set_setting(conn, "rec_last", str(now_ts + 900))
    print("recovery failed", flush=True)


def maybe_backup(conn, tg):
    if setting(conn, "backup_on", "1") != "1":
        return
    chat = setting(conn, "backup_chat", "").strip()
    if not re.fullmatch(r"-?\d{6,20}", chat):
        return
    last = int(setting(conn, "backup_last", "0") or 0)
    now_ts = int(time.time())
    if now_ts < last:
        return
    ok, _msg = _send_backup_to_chat(conn, tg, chat)
    if ok:
        set_setting(conn, "backup_last_ok", str(now_ts))
        set_setting(conn, "backup_last", str(now_ts + _backup_every_h(conn) * 3600))
        return
    set_setting(conn, "backup_last", str(now_ts + 900))
    print("backup failed", flush=True)


def _otp_loop(token):
    conn = db(init_schema=False)
    tg = Telegram(token)
    pause = float(VPS_PROFILE["otp_loop_sleep"])
    while True:
        try:
            maybe_otp(conn, tg)
        except Exception as exc:
            print(f"otp failed: {type(exc).__name__}", flush=True)
        time.sleep(pause)


def _bc_loop(token):
    conn = db(init_schema=False)
    tg = Telegram(token)
    while True:
        did = False
        try:
            if setting(conn, "bc_queue", ""):
                did = bool(_drain_bc(conn, tg))
        except Exception as exc:
            print(f"broadcast failed: {type(exc).__name__}", flush=True)
        time.sleep(0.15 if did else 0.8)


def _side(token):
    conn = db(init_schema=False)
    tg = Telegram(token)
    tick = 0
    while True:
        jobs = [(maybe_vanish, "vanish"), (maybe_purge_otp_group, "otp_purge")]
        if tick % 3 == 0:
            jobs.extend([(maybe_auto, "auto"), (maybe_backup, "backup"), (maybe_recovery, "recovery"), (run_due, "schedule")])
        for job, label in jobs:
            try:
                job(conn, tg)
            except Exception as exc:
                print(f"{label} failed: {type(exc).__name__}", flush=True)
        tick = (tick + 1) % 1000
        time.sleep(1.0)


def _warm_tg_pools(token):
    tokens = [token] + [t for t in _OTP_BOTS if t and t != token]
    warm_n = min(4, max(2, VPS_PROFILE["cpus"]))
    for tok in tokens:
        pool = _tg_http_pool(tok)
        ctx = ssl.create_default_context() if os.environ.get("TELEGRAM_SSL_VERIFY", "0") == "1" else ssl._create_unverified_context()
        for _ in range(warm_n if tok == token else 2):
            try:
                c = _FastHTTPSConnection("api.telegram.org", timeout=6, context=ctx)
                c.connect()
                pool.put_nowait((c, time.monotonic()))
            except Exception:
                break


_LANE = threading.local()
_USER_LOCKS = {}
_USER_LOCKS_GUARD = threading.Lock()


def _user_lock_for(key):
    with _USER_LOCKS_GUARD:
        lock = _USER_LOCKS.get(key)
        if lock is None:
            if len(_USER_LOCKS) > 65536:
                _USER_LOCKS.clear()
            lock = threading.Lock()
            _USER_LOCKS[key] = lock
        return lock


def _update_key(update):
    if "callback_query" in update:
        return "u:" + str(((update["callback_query"].get("from") or {}).get("id")) or "0")
    if "message" in update:
        return "u:" + str(((update["message"].get("from") or {}).get("id")) or ((update["message"].get("chat") or {}).get("id")) or "0")
    return "sys"


def _boot_lane(token):
    _LANE.conn = db(init_schema=False)
    _LANE.tg = Telegram(token)


def _run_update(update):
    key = _update_key(update)
    lock = _user_lock_for(key)
    with lock:
        try:
            handle(_LANE.conn, update, _LANE.tg)
        except Exception as exc:
            print(f"update failed: {type(exc).__name__}", flush=True)


def _emoji_ids():
    ids = [str(aid) for aid, _fb in list(ICONS.values()) + list(APPS.values()) if str(aid).isdigit()]
    conn = None
    try:
        conn = db(init_schema=False)
        for query in (
            "SELECT icon FROM countries",
            "SELECT icon FROM applications",
        ):
            for row in conn.execute(query):
                icon = str(row["icon"] or "")
                if icon.isdigit():
                    ids.append(icon)
        raw = setting(conn, "menu_json", "")
        try:
            saved = json.loads(raw) if raw else []
        except json.JSONDecodeError:
            saved = []
        for item in saved if isinstance(saved, list) else []:
            icon = str((item or {}).get("icon") or "")
            if icon.isdigit():
                ids.append(icon)
    except Exception:
        pass
    finally:
        if conn is not None:
            conn.close()
    return list(dict.fromkeys(ids))


def _warm_once():
    """Load official sticker alts. A wrong inner emoji makes the sticker look dead."""
    uniq = _emoji_ids()
    if not uniq or not _BOT_TOKEN:
        return False
    found = {}
    for offset in range(0, len(uniq), 200):
        chunk = uniq[offset:offset + 200]
        try:
            res = Telegram(_BOT_TOKEN).call("getCustomEmojiStickers", {"custom_emoji_ids": chunk}, timeout=20)
        except Exception:
            res = {}
        if not res.get("ok"):
            continue
        for item in res.get("result") or []:
            eid = str(item.get("custom_emoji_id") or "")
            alt = str(item.get("emoji") or "")
            if eid and alt:
                found[eid] = alt
    if not found:
        return False
    with _ALT_LOCK:
        _ALT_CACHE.update(found)
        size = len(_ALT_CACHE)
    if size != getattr(_warm_once, "seen", -1):
        _warm_once.seen = size
        print(f"emoji alts {size}", flush=True)
    return True


def _keep_alts():
    while True:
        try:
            _warm_once()
        except Exception:
            pass
        time.sleep(90)


def main():
    load_env()
    token = load_vault().strip()
    if not token:
        raise SystemExit("Stop.")
    conn = db(init_schema=True)
    seed(conn, [])
    for _try in range(5):
        if _warm_once():
            break
        time.sleep(2)
    threading.Thread(target=_keep_alts, daemon=True).start()
    threading.Thread(target=_warm_tg_pools, args=(token,), daemon=True).start()
    tg = Telegram(token, dedicated=True)
    me = tg.call("getMe")
    if not me.get("ok"):
        raise SystemExit(f"Telegram login failed: {me.get('description')}")
    global _BOT_LINK
    username = str((me.get("result") or {}).get("username") or "").strip()
    if username:
        _BOT_LINK = f"https://t.me/{username}"
    tg.call("deleteWebhook", {"drop_pending_updates": False})
    tg.call("setMyCommands", {"commands": [
        {"command": "start", "description": "Open SMS ZONE"},
    ]})
    tg.call("deleteMyCommands", {"scope": {"type": "chat", "chat_id": int(OWNER_ID)}})
    workers_n = int(VPS_PROFILE["update_workers"])
    print(f"online [vps={VPS_PROFILE['cpus']}c/{VPS_PROFILE['ram_mb']}MB scale={VPS_PROFILE['power']:.1f}x workers={workers_n}]", flush=True)
    threading.Thread(target=_otp_loop, args=(token,), daemon=True).start()
    threading.Thread(target=_bc_loop, args=(token,), daemon=True).start()
    threading.Thread(target=_side, args=(token,), daemon=True).start()
    pool = ThreadPoolExecutor(max_workers=workers_n, initializer=_boot_lane, initargs=(token,))
    offset = 0
    while True:
        try:
            updates = tg.call("getUpdates", {"offset": offset, "limit": 100, "timeout": 25, "allowed_updates": ["message", "callback_query", "my_chat_member"]}, timeout=35)
            if not updates.get("ok"):
                time.sleep(1.5)
                continue
            batch = updates.get("result") or []
            if not batch:
                continue
            offset = int(batch[-1]["update_id"]) + 1
            for upd in batch:
                pool.submit(_run_update, upd)
        except Exception as exc:
            print(f"poll failed: {type(exc).__name__}", flush=True)
            time.sleep(1.5)
            try:
                pool.shutdown(wait=False, cancel_futures=True)
            except Exception:
                pass
            pool = ThreadPoolExecutor(max_workers=workers_n, initializer=_boot_lane, initargs=(token,))


if __name__ == "__main__":
    main()
