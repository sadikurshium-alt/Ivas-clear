# SMS ZONE Telegram Bot

## Quick Setup (VPS / Local)

1. Install Python 3.10+ (no third-party packages required; `phonenumbers` is optional).
   ```bash
   pip install -r requirements.txt
   ```
2. Configure your BotFather token, Admin Telegram ID, and Admin Gate Passcode (8-64 alphanumeric chars):
   ```bash
   python3 set_token.py "YOUR_BOTFATHER_TOKEN" "YOUR_TELEGRAM_ID" "YourPasscode12"
   ```
3. Start the bot:
   ```bash
   python3 bot.py
   ```
4. Send `/start` to your bot on Telegram, or send your Admin Gate Passcode directly in DM to unlock the Admin Console.
