#!/usr/bin/env bash
set -e
DIR="$(cd "$(dirname "$0")" && pwd)"
PY="$(command -v python3)"
"$PY" -m pip install -r "$DIR/requirements.txt" >/dev/null 2>&1 || "$PY" -m pip install --break-system-packages -r "$DIR/requirements.txt" >/dev/null 2>&1 || true
cat <<EOF | sudo tee /etc/systemd/system/sms-zone-bot.service >/dev/null
[Unit]
Description=SMS ZONE Telegram Bot
After=network-online.target
Wants=network-online.target

[Service]
Type=simple
WorkingDirectory=$DIR
ExecStart=$PY -u $DIR/bot.py
Restart=always
RestartSec=5

[Install]
WantedBy=multi-user.target
EOF
sudo systemctl daemon-reload
sudo systemctl enable --now sms-zone-bot
sudo systemctl status sms-zone-bot --no-pager -l || true
