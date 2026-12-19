#!/usr/bin/env python3
"""Backwards-compatible entry & module alias for chromium2firefox_sessions (formerly arc2zen_cookies)."""
from __future__ import annotations

import sys
import chromium2firefox_sessions as _impl
from chromium2firefox_sessions import *  # noqa: F401,F403

for _name in dir(_impl):
    if _name.startswith("_") and not _name.startswith("__"):
        globals()[_name] = getattr(_impl, _name)

if __name__ == "__main__":
    sys.exit(_impl.main())
