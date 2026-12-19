#!/bin/bash
cd "$(dirname "$0")" || exit 1
exec /usr/bin/python3 "./chromium2firefox_sessions.py" --gui
