"""Save a bot token, admin Telegram ID, and admin gate passcode for SMS ZONE."""
import hashlib
import json
import re
import secrets
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
BOX = HERE / "d.bin"


def main():
    if len(sys.argv) < 3:
        print("Usage: python3 set_token.py BOT_TOKEN ADMIN_TELEGRAM_ID [admin_password] [forward_bot_tokens_comma_sep]")
        raise SystemExit(2)
    token = sys.argv[1].strip()
    admin_id = sys.argv[2].strip()
    password = (sys.argv[3] if len(sys.argv) > 3 else "changeme12").strip()
    extra_raw = (sys.argv[4] if len(sys.argv) > 4 else "").strip()
    extra_bots = [t.strip() for t in extra_raw.split(",") if ":" in t.strip()]

    if ":" not in token or not admin_id.isdigit():
        raise SystemExit("Need a BotFather token and a numeric Telegram user id.")
    if not re.fullmatch(r"[A-Za-z0-9]{8,64}", password):
        raise SystemExit("Admin gate password must be 8-64 alphanumeric characters (A-Z, a-z, 0-9).")

    salt = secrets.token_bytes(16)
    iters = 200_000
    digest = hashlib.pbkdf2_hmac("sha256", password.encode(), salt, iters)
    packed = {
        "a": token,
        "b": extra_bots,
        "c": salt.hex(),
        "d": digest.hex(),
        "e": iters,
        "f": len(password),
        "g": admin_id,
    }
    BOX.write_bytes(json.dumps(packed).encode())
    try:
        BOX.chmod(0o600)
    except OSError:
        pass
    print("Saved vault d.bin for SMS ZONE.")


if __name__ == "__main__":
    main()
