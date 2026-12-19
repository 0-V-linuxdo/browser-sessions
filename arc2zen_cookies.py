#!/usr/bin/env python3
"""Backwards-compatible alias module for browser_sessions."""
from __future__ import annotations

import sys
import browser_sessions as _impl
from browser_sessions import *  # noqa: F401,F403

for _name in dir(_impl):
    if _name.startswith("_") and not _name.startswith("__"):
        globals()[_name] = getattr(_impl, _name)

if __name__ == "__main__":
    sys.exit(_impl.main())
