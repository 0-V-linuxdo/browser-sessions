#!/bin/bash
cd "$(dirname "$0")" || exit 1
exec /usr/bin/python3 "./browser_sessions.py" --gui --port 18924
