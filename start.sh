#!/usr/bin/env bash
set -e
cd "$(dirname "$0")"
if command -v apt-get >/dev/null 2>&1; then
  if ! command -v python3 >/dev/null 2>&1; then
    sudo apt-get update -y && sudo apt-get install -y python3 python3-pip || true
  fi
fi
python3 -m pip install -r requirements.txt >/dev/null 2>&1 || python3 -m pip install --break-system-packages -r requirements.txt >/dev/null 2>&1 || true
pkill -f "python3 -u bot.py" >/dev/null 2>&1 || true
nohup python3 -u bot.py > bot.log 2>&1 &
echo "SMS ZONE Bot started (PID $!). Logs: tail -f bot.log"
