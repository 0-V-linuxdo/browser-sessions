#!/usr/bin/env python3
"""
arc2zen_cookies.py — Seamless Arc -> Zen Browser Cookie Migrator (with Visual Site Picker)
Modeled after Ardia Browser's open-source Rust migration pipeline (ardia-browser/ardia).

Zero third-party dependencies (runs directly on macOS /usr/bin/python3, Linux, and Windows).

Pipeline stages (aligned with Ardia's crates/ardia-import-readers & crates/ardia-app/src/import*):
  1. Discovery, Space/Container Correlation & Keychain-Free Site Catalog:
     - Locates Arc User Data profiles (Default, Profile 1, ...), Local State display names,
       and StorableSidebar.json Space -> Profile bindings (excluding littleBrowser).
     - Locates Zen Browser profiles (installs.ini + profiles.ini), Firefox Containers
       (containers.json, honoring zen.containers.create-default-identities=false and internal
       non-public IDs), and Zen Workspaces (pure-Python mozLz4 reader for zen-sessions.jsonlz4)
       to map each Arc Profile to its exact Zen userContextId container.
     - Scans all sites (grouped by eTLD+1 baseDomain) without touching Keychain, detecting
       login/auth cookie signatures, ad/tracker domains, last-active timestamps, and live
       comparison against Zen's existing cookies.sqlite.
  2. Isolated Read-Only SQLite Snapshot (Ardia Snapshot::copying):
     - Copies Arc's Cookies + -wal + -journal (omitting live -shm) into a 0700 temp directory
       and opens via read-only URI (mode=ro) so SQLite reconstructs WAL state privately without
       touching Arc's live files or shared-memory index.
  3. Ephemeral Key Unlock & Domain-Bound Decryption (Ardia chromium_secrets.rs):
     - Unlocks ("Arc Safe Storage", "Arc") from macOS Keychain (or Windows DPAPI Local State)
       lazily in memory only; zeroes derived key buffers immediately on exit.
     - Decrypts Chromium v10 AES-128-CBC via macOS native CommonCrypto (ctypes CCCrypt, zero pip
       deps, zero key exposure in process argv), Python cryptography, or OpenSSL fallback
       (plus Windows AES-256-GCM and legacy DPAPI blobs).
     - Enforces Chromium meta version >= 24 SHA-256(host_key) 32-byte prefix verification and
       rejects ambiguous rows with both plaintext value and encrypted_value set.
  4. Schema-Aware Chromium -> Gecko Conversion (Gecko CookiePersistentStorage.cpp):
     - Inspects PRAGMA user_version & PRAGMA table_info(moz_cookies) on Zen's cookies.sqlite.
     - Writes Unix milliseconds for Gecko Schema >= 16 (Firefox 142+ / Zen 1.24b+) and Unix
       seconds for legacy Schema <= 15 so imported login sessions never expire as 1970 on launch.
     - Supports Schema 15+ SAMESITE_UNSET (256), monotonically unique creationTime (µs),
       updateTime (µs), multi-profile isolation (^userContextId=N), and CHIPS partitioned cookies
       (^userContextId=N&partitionKey=%28scheme%2CbaseDomain%29 + isPartitionedAttributeSet=1).
  5. Process Guard, Atomic SHA-256 Backup & Transactional Write:
     - Checks whether Zen is running (with optional --quit-zen via clean POSIX SIGTERM, no osascript),
       creates timestamped backups with a SHA-256 manifest, commits inside BEGIN IMMEDIATE, and
       checkpoints WAL.
  6. Read-Back Target Verification & Interactive Visual Site Picker (--gui / sites):
     - Verifies persisted counts and SQLite quick_check directly in Zen's cookies.sqlite after
       commit, and provides both a CLI (`sites`, `scan`, `import`, `rollback`) and an interactive
       local Web UI (`--gui`) with search, auth-site auto-detection, Zen diffing, and Shift+Click
       site-level filtering.
"""

from __future__ import annotations

import argparse
import configparser
import ctypes
import ctypes.util
import dataclasses
import datetime as dt
import hashlib
import hmac
import http.server
import ipaddress
import json
import os
import re
import secrets
import shutil
import signal
import sqlite3
import struct
import subprocess
import sys
import tempfile
import time
import urllib.parse
import webbrowser
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence, Set, Tuple


TOOL_VERSION = "1.2.0"
CHROMIUM_EPOCH_OFFSET_US = 11_644_473_600_000_000
MAX_UNIX_SECONDS = 253_402_300_799  # 9999-12-31T23:59:59Z
MAX_UNIX_MILLIS = MAX_UNIX_SECONDS * 1000
MAX_SECRET_FIELD_BYTES = 1024 * 1024  # 1 MiB (matches Ardia MAX_SECRET_FIELD_BYTES)
MAX_SIDEBAR_BYTES = 64 * 1024 * 1024  # 64 MiB (matches Ardia SIDEBAR_BYTES)
GECKO_SAMESITE_UNSET = 256
DPAPI_RAW_HEADER = b"\x01\x00\x00\x00\xd0\x8c\x9d\xdf"

CHROME_PBKDF2_SALT = b"saltysalt"
CHROME_PBKDF2_ITERATIONS_MACOS = 1003
CHROME_AES128_KEY_LEN = 16
CHROME_CBC_IV = b" " * 16

CONTAINER_PALETTE: List[Tuple[str, str]] = [
    ("briefcase", "blue"),
    ("circle", "turquoise"),
    ("chill", "green"),
    ("fruit", "orange"),
    ("pet", "purple"),
    ("tree", "pink"),
    ("vacation", "yellow"),
    ("fence", "red"),
]

COMMON_TWO_LEVEL_PUBLIC_SUFFIXES: Set[str] = {
    "co.uk", "org.uk", "me.uk", "ac.uk", "gov.uk", "net.uk",
    "com.cn", "net.cn", "org.cn", "gov.cn", "edu.cn", "ac.cn",
    "com.hk", "edu.hk", "gov.hk", "net.hk", "org.hk",
    "com.tw", "edu.tw", "gov.tw", "net.tw", "org.tw",
    "co.jp", "ne.jp", "or.jp", "ac.jp", "go.jp", "ed.jp", "lg.jp",
    "co.kr", "or.kr", "ne.kr", "re.kr", "pe.kr", "go.kr", "ac.kr",
    "com.au", "net.au", "org.au", "edu.au", "gov.au", "asn.au", "id.au",
    "co.nz", "net.nz", "org.nz", "govt.nz", "ac.nz",
    "com.sg", "edu.sg", "gov.sg", "net.sg", "org.sg",
    "com.my", "net.my", "org.my", "edu.my", "gov.my",
    "co.in", "net.in", "org.in", "gen.in", "firm.in", "ind.in", "ac.in", "gov.in",
    "com.br", "net.br", "org.br", "gov.br", "edu.br",
    "com.mx", "org.mx", "gob.mx", "edu.mx",
    "com.ar", "org.ar", "gob.ar", "edu.ar",
    "co.za", "org.za", "net.za", "gov.za", "ac.za",
    "co.il", "org.il", "ac.il", "gov.il",
    "com.tr", "org.tr", "edu.tr",
    "com.ua", "org.ua", "net.ua", "edu.ua", "gov.ua",
    "com.pl", "net.pl", "org.pl", "edu.pl", "gov.pl",
    "eu.org", "github.io", "gitlab.io", "vercel.app", "netlify.app",
    "pages.dev", "workers.dev", "web.app", "firebaseapp.com", "appspot.com",
}

# Pure ad-tech / telemetry third-party domains (never user-facing login portals)
PURE_TRACKER_BASE_DOMAINS: Set[str] = {
    "doubleclick.net", "googlesyndication.com", "googleadservices.com",
    "google-analytics.com", "googletagmanager.com", "googletagservices.com",
    "clarity.ms", "hotjar.com", "criteo.com", "criteo.net", "taboola.com",
    "outbrain.com", "rubiconproject.com", "pubmatic.com", "adnxs.com",
    "adsrvr.org", "casalemedia.com", "demdex.net", "omtrdc.net",
    "scorecardresearch.com", "quantserve.com", "rlcdn.com", "bluekai.com",
    "krxd.net", "liadm.com", "bidswitch.net", "openx.net", "3lift.com",
    "sharethrough.com", "indexww.com", "smartadserver.com", "adsafeprotected.com",
    "moatads.com", "chartbeat.net", "segment.io", "mixpanel.com", "amplitude.com",
    "appsflyer.com", "adjust.com", "branch.io", "nr-data.net", "bugsnag.com",
}

EXACT_AUTH_COOKIE_NAMES_LOWER: Set[str] = {
    # GitHub / GitLab
    "user_session", "dotcom_user", "logged_in", "__host-user_session_same_site", "_gitlab_session",
    # Google / YouTube
    "sid", "hsid", "ssid", "apisid", "sapisid", "__secure-1psid", "__secure-3psid",
    "__secure-1papisid", "__secure-3papisid", "lsid", "__host-gaps",
    # X (Twitter) / Reddit / Discord / Telegram
    "auth_token", "ct0", "twid", "reddit_session", "token_v2",
    # Discourse / Linux.do / NodeSeek / V2EX
    "_t", "_forum_session", "a2",
    # Bilibili / Zhihu / Weibo / Taobao / JD / Baidu / Douyin
    "sessdata", "bili_jct", "dedeuserid", "z_c0", "sub", "subp", "cookie2", "_tb_token_",
    "bduss", "bduss_bfess", "stoken", "sessionid_ss", "sid_tt", "uid_tt",
    # LinkedIn / Notion / Linear / Figma / Vercel / OpenAI / Anthropic / Cursor
    "li_at", "token_v2", "__secure-next-auth.session-token", "next-auth.session-token",
    "__host-next-auth.csrf-token", "authjs.session-token", "__secure-authjs.session-token",
    "__session", "__client", "__clerk_db_jwt", "workos-session",
    # Standard web frameworks
    "session", "sessionid", "session_id", "jsessionid", "phpsessid", "connect.sid",
    "asp.net_sessionid", "laravel_session", "rack.session", "_session_id",
    "access_token", "refresh_token", "id_token", "jwt", "authtoken", "remember_token",
    "remember_user_token",
}

ANALYTICS_COOKIE_PREFIXES_LOWER: Tuple[str, ...] = (
    "_ga", "_gid", "_gat", "_gcl_", "_fbp", "_fbc", "_uet", "_clck", "_clsk",
    "hm_lvt", "hm_lpvt", "__utm", "_pk_", "mp_", "ajs_", "optimizely",
    "_ym_", " intercom-", "intercom-", "amplitude_", "_hj",
)

AUTH_NAME_TOKEN_RE = re.compile(
    r"(?:^|[_.-])(sess(?:ion)?|auth|token|jwt|oauth|login|sso|userid|uid|psid|ssid|hsid|remember)(?:$|[_.-]|[0-9])",
    re.IGNORECASE,
)


def is_likely_auth_cookie_name(name: str, is_httponly: int = 0, is_secure: int = 0) -> bool:
    """Heuristically identify login/session cookies from unencrypted cookie names & flags."""
    n = (name or "").strip()
    if not n:
        return False
    low = n.lower()
    if low.startswith(ANALYTICS_COOKIE_PREFIXES_LOWER) or low in {"ide", "test_cookie", "nid", "1p_jar", "aec"}:
        return False
    if low in EXACT_AUTH_COOKIE_NAMES_LOWER:
        return True
    if (low.startswith("__host-") or low.startswith("__secure-")) and (is_httponly or is_secure):
        if any(k in low for k in ("sess", "auth", "token", "sid", "psid", "user", "login", "jwt")):
            return True
    if AUTH_NAME_TOKEN_RE.search(low):
        return True
    return False


class MigrationError(Exception):
    def __init__(self, message: str, code: str = "migration_error") -> None:
        super().__init__(message)
        self.code = code


@dataclasses.dataclass
class ArcProfileInfo:
    dir_name: str
    display_name: str
    account_email: str
    profile_dir: Path
    cookies_db_path: Path
    space_names: List[str] = dataclasses.field(default_factory=list)
    total_rows: int = 0
    encrypted_rows: int = 0


@dataclasses.dataclass
class ZenContainerInfo:
    user_context_id: int
    name: str
    icon: str = "circle"
    color: str = "blue"
    public: bool = True


@dataclasses.dataclass
class ZenWorkspaceInfo:
    uuid: str
    name: str
    container_tab_id: int


@dataclasses.dataclass
class ZenProfileInfo:
    name: str
    path: Path
    is_default: bool
    cookies_db_path: Path
    containers_path: Path
    sessions_path: Path
    schema_version: int
    containers: List[ZenContainerInfo] = dataclasses.field(default_factory=list)
    all_reserved_context_ids: Set[int] = dataclasses.field(default_factory=set)
    last_user_context_id: int = 0
    workspaces: List[ZenWorkspaceInfo] = dataclasses.field(default_factory=list)


@dataclasses.dataclass
class ProfileMapping:
    arc_dir_name: str
    arc_display_name: str
    arc_spaces: List[str]
    user_context_id: int
    container_name: str
    match_reason: str
    needs_container_creation: bool = False


@dataclasses.dataclass
class SiteCatalogEntry:
    base_domain: str
    hosts: List[str]
    arc_profiles: List[str]
    persistent_count: int
    session_count: int
    partitioned_count: int
    expired_count: int
    cookie_names: List[str]
    auth_cookie_names: List[str]
    has_auth_signal: bool
    is_tracker_domain: bool
    last_active_ms: int
    zen_existing_count: int
    arc_has_newer: bool


@dataclasses.dataclass
class ConvertedCookie:
    origin_attributes: str
    name: str
    value: str
    host: str
    base_domain: str
    path: str
    expiry_sec: int
    expiry_ms: int
    last_accessed_us: int
    creation_time_us: int
    update_time_us: int
    is_secure: int
    is_httponly: int
    same_site_modern: int
    same_site_legacy: int
    raw_same_site: int
    scheme_map: int
    is_partitioned: int
    source_profile: str


@dataclasses.dataclass
class ProfileImportStats:
    arc_profile: str
    arc_display_name: str
    user_context_id: int
    container_name: str
    read_total: int = 0
    added: int = 0
    updated: int = 0
    skipped_existing: int = 0
    skipped_expired: int = 0
    skipped_session: int = 0
    skipped_partitioned: int = 0
    skipped_domain_filter: int = 0
    skipped_invalid: int = 0
    decrypt_failed: int = 0
    v20_unsupported: int = 0
    domain_counts: Dict[str, int] = dataclasses.field(default_factory=dict)


@dataclasses.dataclass
class ImportRunReport:
    dry_run: bool
    arc_root: str
    zen_profile: str
    zen_schema_version: int
    expiry_unit: str
    backup_dir: Optional[str]
    created_containers: List[ZenContainerInfo]
    profile_stats: List[ProfileImportStats]
    verified_target_total: Optional[int] = None

    def summary_totals(self) -> Dict[str, int]:
        keys = (
            "read_total",
            "added",
            "updated",
            "skipped_existing",
            "skipped_expired",
            "skipped_session",
            "skipped_partitioned",
            "skipped_domain_filter",
            "skipped_invalid",
            "decrypt_failed",
            "v20_unsupported",
        )
        return {k: sum(getattr(s, k) for s in self.profile_stats) for k in keys}


# ---------------------------------------------------------------------------
# Pure-Python Mozilla mozLz4 Decompressor
# ---------------------------------------------------------------------------

def decompress_mozlz4(data: bytes) -> bytes:
    if len(data) < 12 or data[:8] != b"mozLz40\x00":
        raise ValueError("Invalid mozLz4 magic header")
    expected_size = struct.unpack_from("<I", data, 8)[0]
    if expected_size == 0:
        return b""
    if expected_size > 256 * 1024 * 1024:
        raise ValueError(f"Refusing oversized mozLz4 payload ({expected_size} bytes)")

    out = bytearray()
    pos = 12
    end = len(data)

    while pos < end:
        token = data[pos]
        pos += 1
        lit_len = token >> 4
        if lit_len == 15:
            while True:
                if pos >= end:
                    raise ValueError("Truncated mozLz4 literal length")
                extra = data[pos]
                pos += 1
                lit_len += extra
                if extra != 255:
                    break
        if pos + lit_len > end:
            raise ValueError("Truncated mozLz4 literal bytes")
        out.extend(data[pos : pos + lit_len])
        pos += lit_len
        if pos >= end:
            break
        if pos + 2 > end:
            raise ValueError("Truncated mozLz4 match offset")
        offset = data[pos] | (data[pos + 1] << 8)
        pos += 2
        if offset == 0 or offset > len(out):
            raise ValueError(f"Invalid mozLz4 back-reference offset {offset}")
        match_len = (token & 0x0F) + 4
        if (token & 0x0F) == 15:
            while True:
                if pos >= end:
                    raise ValueError("Truncated mozLz4 match length")
                extra = data[pos]
                pos += 1
                match_len += extra
                if extra != 255:
                    break
        start = len(out) - offset
        if offset >= match_len:
            out.extend(out[start : start + match_len])
        else:
            for i in range(match_len):
                out.append(out[start + i])

    if len(out) != expected_size:
        raise ValueError(f"mozLz4 uncompressed size mismatch: got {len(out)}, expected {expected_size}")
    return bytes(out)


# ---------------------------------------------------------------------------
# Domain / eTLD+1 / CHIPS OriginAttributes Helpers
# ---------------------------------------------------------------------------

def strip_brackets_and_dots(host: str) -> str:
    h = host.strip().lower()
    if h.startswith("."):
        h = h.lstrip(".")
    if h.endswith("."):
        h = h.rstrip(".")
    return h


def is_ip_host(host: str) -> bool:
    candidate = host.strip()
    if candidate.startswith("[") and candidate.endswith("]"):
        candidate = candidate[1:-1]
    try:
        ipaddress.ip_address(candidate)
        return True
    except ValueError:
        return False


def compute_base_domain(raw_host: str) -> str:
    h = raw_host.strip().lower()
    if h.startswith("[") and h.endswith("]"):
        return h[1:-1]
    h = strip_brackets_and_dots(h)
    if not h:
        return ""
    if is_ip_host(h) or "." not in h:
        return h
    labels = [lbl for lbl in h.split(".") if lbl]
    if len(labels) <= 2:
        return ".".join(labels)
    last_two = ".".join(labels[-2:])
    if last_two in COMMON_TWO_LEVEL_PUBLIC_SUFFIXES and len(labels) >= 3:
        return ".".join(labels[-3:])
    if len(labels[-1]) == 2 and labels[-2] in {"co", "com", "org", "net", "gov", "edu", "ac"} and len(labels) >= 3:
        return ".".join(labels[-3:])
    return last_two


def format_gecko_partition_key(top_frame_site_key: str) -> Optional[str]:
    raw = (top_frame_site_key or "").strip()
    if not raw or "://" not in raw:
        return None
    parsed = urllib.parse.urlsplit(raw)
    scheme = (parsed.scheme or "").lower()
    hostname = (parsed.hostname or "").lower()
    if scheme not in ("http", "https") or not hostname:
        return None
    base = hostname if is_ip_host(hostname) else compute_base_domain(hostname)
    if not base:
        return None
    base_sanitized = base.replace(":", "+")
    try:
        port = parsed.port
    except ValueError:
        return None
    default_port = 443 if scheme == "https" else 80
    pk_tuple = f"({scheme},{base_sanitized},{port})" if (port is not None and port != default_port) else f"({scheme},{base_sanitized})"
    return urllib.parse.quote(pk_tuple, safe="+")


def build_origin_attributes(user_context_id: int, encoded_partition_key: Optional[str]) -> str:
    parts: List[str] = []
    if user_context_id > 0:
        parts.append(f"userContextId={user_context_id}")
    if encoded_partition_key:
        parts.append(f"partitionKey={encoded_partition_key}")
    return ("^" + "&".join(parts)) if parts else ""


def domain_matches_filter(
    host_key: str,
    include_filters: Sequence[str] = (),
    exclude_filters: Sequence[str] = (),
) -> bool:
    clean_host = strip_brackets_and_dots(host_key)
    if exclude_filters:
        for ex in exclude_filters:
            clean_ex = strip_brackets_and_dots(ex)
            if clean_ex and (clean_host == clean_ex or clean_host.endswith("." + clean_ex)):
                return False
    if not include_filters:
        return True
    for flt in include_filters:
        clean_flt = strip_brackets_and_dots(flt)
        if clean_flt and (clean_host == clean_flt or clean_host.endswith("." + clean_flt)):
            return True
    return False


# ---------------------------------------------------------------------------
# Isolated SQLite Snapshot (Ardia sqlite.rs Snapshot::copying)
# ---------------------------------------------------------------------------

class SQLiteSnapshot:
    def __init__(self, source_db: Path, prefix: str = "arc2zen-snap-") -> None:
        self.source_db = source_db
        self._tmp_dir: Optional[Path] = None
        self.db_path: Optional[Path] = None
        self._prefix = prefix

    def __enter__(self) -> Path:
        if not self.source_db.exists():
            raise MigrationError(f"Database file not found: {self.source_db}", "db_missing")
        real_src = self.source_db.resolve(strict=True) if self.source_db.is_symlink() else self.source_db
        tmp_dir = Path(tempfile.mkdtemp(prefix=self._prefix))
        if os.name != "nt":
            tmp_dir.chmod(0o700)
        self._tmp_dir = tmp_dir
        dst = tmp_dir / self.source_db.name
        try:
            shutil.copyfile(real_src, dst)
            if os.name != "nt":
                dst.chmod(0o600)
            for suffix in ("-wal", "-journal"):
                companion = Path(str(real_src) + suffix)
                if companion.is_file():
                    dst_comp = Path(str(dst) + suffix)
                    shutil.copyfile(companion, dst_comp)
                    if os.name != "nt":
                        dst_comp.chmod(0o600)
        except PermissionError as exc:
            self._cleanup()
            raise MigrationError(
                f"权限不足，无法读取 {self.source_db}。如被 macOS 拦截，请在系统设置中为终端授予“完全磁盘访问权限”。",
                "db_permission",
            ) from exc
        except OSError as exc:
            self._cleanup()
            raise MigrationError(f"创建数据库快照失败 ({self.source_db}): {exc}", "db_snapshot_failed") from exc
        self.db_path = dst
        return dst

    @staticmethod
    def connect_readonly(snap_path: Path) -> sqlite3.Connection:
        uri = f"file:{urllib.parse.quote(str(snap_path))}?mode=ro"
        return sqlite3.connect(uri, uri=True, timeout=2.0)

    def _cleanup(self) -> None:
        if self._tmp_dir and self._tmp_dir.exists():
            shutil.rmtree(self._tmp_dir, ignore_errors=True)
        self._tmp_dir = None

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self._cleanup()


# ---------------------------------------------------------------------------
# Keychain-Free Site Catalog Scanner (Powers Visual Site Picker & `sites` CLI)
# ---------------------------------------------------------------------------

def scan_site_catalog(
    arc_profiles: Sequence[ArcProfileInfo],
    zen_profile: Optional[ZenProfileInfo] = None,
) -> List[SiteCatalogEntry]:
    """
    Scan all sites across the given Arc profiles using unencrypted SQLite columns ONLY
    (zero Keychain prompts!) and compare against Zen's existing cookies.sqlite.
    """
    now_us = int(time.time() * 1_000_000)
    now_ms = now_us // 1000
    now_sec = now_ms // 1000

    # 1. Read existing Zen cookie counts & latest update timestamps per base_domain
    zen_domain_stats: Dict[str, List[int]] = {}  # base_domain -> [count, max_ts_us]
    if zen_profile is not None and zen_profile.cookies_db_path.is_file():
        try:
            with SQLiteSnapshot(zen_profile.cookies_db_path) as snap_zen:
                conn = SQLiteSnapshot.connect_readonly(snap_zen)
                try:
                    cur = conn.cursor()
                    cur.execute("PRAGMA user_version")
                    vrow = cur.fetchone()
                    z_ver = int(vrow[0]) if vrow and vrow[0] else zen_profile.schema_version
                    use_ms = z_ver >= 16
                    cur.execute("PRAGMA table_info(moz_cookies)")
                    z_cols = {r[1] for r in cur.fetchall()}
                    ts_expr = "COALESCE(updateTime, creationTime, 0)" if "updateTime" in z_cols else "COALESCE(creationTime, 0)"
                    exp_threshold = now_ms if use_ms else now_sec
                    cur.execute(
                        f"SELECT host, {ts_expr} FROM moz_cookies WHERE expiry = 0 OR expiry > ?",
                        (exp_threshold,),
                    )
                    for z_host, z_ts in cur.fetchall():
                        bd = compute_base_domain(str(z_host or ""))
                        if not bd:
                            continue
                        rec = zen_domain_stats.get(bd)
                        ts_val = int(z_ts or 0)
                        if rec is None:
                            zen_domain_stats[bd] = [1, ts_val]
                        else:
                            rec[0] += 1
                            if ts_val > rec[1]:
                                rec[1] = ts_val
                finally:
                    conn.close()
        except Exception:
            pass

    # 2. Aggregate Arc unencrypted cookie metadata grouped by base_domain
    grouped: Dict[str, Dict[str, Any]] = {}

    for ap in arc_profiles:
        with SQLiteSnapshot(ap.cookies_db_path) as snap_arc:
            conn = SQLiteSnapshot.connect_readonly(snap_arc)
            try:
                cur = conn.cursor()
                cur.execute("PRAGMA table_info(cookies)")
                avail_cols = {r[1] for r in cur.fetchall()}
                persist_expr = (
                    "has_expires"
                    if "has_expires" in avail_cols
                    else ("is_persistent" if "is_persistent" in avail_cols else "CASE WHEN expires_utc > 0 THEN 1 ELSE 0 END")
                )
                upd_expr = "last_update_utc" if "last_update_utc" in avail_cols else "creation_utc"
                part_expr = "top_frame_site_key" if "top_frame_site_key" in avail_cols else "''"

                cur.execute(
                    f"""
                    SELECT
                        host_key, name, expires_utc, {persist_expr} AS has_expires,
                        is_secure, is_httponly, creation_utc, last_access_utc,
                        {upd_expr} AS last_update_utc, {part_expr} AS top_frame_site_key
                    FROM cookies
                    """
                )
                rows = cur.fetchall()
            finally:
                conn.close()

        for (
            host_key, name, expires_utc, has_expires,
            is_secure, is_httponly, creation_utc, last_access_utc,
            last_update_utc, top_frame_site_key,
        ) in rows:
            host_str = str(host_key or "").strip().lower()
            if not host_str:
                continue
            bd = compute_base_domain(host_str)
            if not bd:
                continue

            entry = grouped.get(bd)
            if entry is None:
                entry = {
                    "hosts": set(),
                    "profiles": set(),
                    "persistent": 0,
                    "session": 0,
                    "partitioned": 0,
                    "expired": 0,
                    "names": set(),
                    "auth_names": set(),
                    "max_active_us": 0,
                    "max_update_us": 0,
                }
                grouped[bd] = entry

            is_sess = (int(has_expires if has_expires is not None else 1) == 0) or (int(expires_utc or 0) <= 0)
            if not is_sess:
                raw_exp_us = int(expires_utc) - CHROMIUM_EPOCH_OFFSET_US
                if raw_exp_us <= now_us:
                    entry["expired"] += 1
                    continue
                entry["persistent"] += 1
            else:
                entry["session"] += 1

            entry["hosts"].add(host_str)
            entry["profiles"].add(ap.dir_name)
            if str(top_frame_site_key or "").strip():
                entry["partitioned"] += 1

            name_str = str(name or "").strip()
            if name_str:
                entry["names"].add(name_str)
                if is_likely_auth_cookie_name(name_str, int(is_httponly or 0), int(is_secure or 0)):
                    entry["auth_names"].add(name_str)

            c_us = chromium_utc_to_unix_us(int(creation_utc or 0)) if creation_utc else 0
            la_us = chromium_utc_to_unix_us(int(last_access_utc or 0)) if last_access_utc else 0
            up_us = chromium_utc_to_unix_us(int(last_update_utc or 0)) if last_update_utc else c_us
            active_us = max(c_us, la_us, up_us)
            if active_us > entry["max_active_us"]:
                entry["max_active_us"] = active_us
            if up_us > entry["max_update_us"]:
                entry["max_update_us"] = up_us

    catalog: List[SiteCatalogEntry] = []
    for bd, info in grouped.items():
        live_total = info["persistent"] + info["session"]
        if live_total == 0:
            continue
        z_stat = zen_domain_stats.get(bd)
        z_count = z_stat[0] if z_stat else 0
        z_max_ts = z_stat[1] if z_stat else 0
        arc_newer = (info["max_update_us"] > z_max_ts) if z_count > 0 else True

        auth_sorted = sorted(info["auth_names"])
        # Order cookie_names with auth cookies first so previews surface the most meaningful names
        other_names = sorted(info["names"] - info["auth_names"])
        ordered_names = (auth_sorted + other_names)[:40]

        is_tracker = (bd in PURE_TRACKER_BASE_DOMAINS) and not auth_sorted

        catalog.append(
            SiteCatalogEntry(
                base_domain=bd,
                hosts=sorted(info["hosts"]),
                arc_profiles=sorted(info["profiles"]),
                persistent_count=info["persistent"],
                session_count=info["session"],
                partitioned_count=info["partitioned"],
                expired_count=info["expired"],
                cookie_names=ordered_names,
                auth_cookie_names=auth_sorted[:20],
                has_auth_signal=bool(auth_sorted),
                is_tracker_domain=is_tracker,
                last_active_ms=info["max_active_us"] // 1000,
                zen_existing_count=z_count,
                arc_has_newer=arc_newer,
            )
        )

    # Default sort: auth sites first, non-tracker first, then total live cookies desc, then domain asc
    catalog.sort(
        key=lambda s: (
            not s.has_auth_signal,
            s.is_tracker_domain,
            -(s.persistent_count + s.session_count),
            s.base_domain,
        )
    )
    return catalog


# ---------------------------------------------------------------------------
# Keychain / DPAPI & AES Decryption Core (CommonCrypto -> cryptography -> openssl)
# ---------------------------------------------------------------------------

def remove_pkcs7_padding(data: bytes) -> Optional[bytes]:
    if not data or (len(data) % 16) != 0:
        return None
    pad_len = data[-1]
    if pad_len < 1 or pad_len > 16:
        return None
    if not hmac.compare_digest(data[-pad_len:], bytes([pad_len]) * pad_len):
        return None
    return data[:-pad_len]


def _build_macos_commoncrypto_cbc_decryptor() -> Optional[Callable[[bytes, bytes, bytes], Optional[bytes]]]:
    if sys.platform != "darwin":
        return None
    try:
        lib_path = ctypes.util.find_library("System") or "/usr/lib/libSystem.B.dylib"
        lib = ctypes.CDLL(lib_path)
        cc_crypt = lib.CCCrypt
        cc_crypt.argtypes = [
            ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32,
            ctypes.c_void_p, ctypes.c_size_t, ctypes.c_void_p,
            ctypes.c_void_p, ctypes.c_size_t, ctypes.c_void_p,
            ctypes.c_size_t, ctypes.POINTER(ctypes.c_size_t),
        ]
        cc_crypt.restype = ctypes.c_int32
    except Exception:
        return None

    def _decrypt(key: bytes, iv: bytes, ciphertext: bytes) -> Optional[bytes]:
        if not ciphertext or (len(ciphertext) % 16) != 0:
            return None
        key_buf = ctypes.create_string_buffer(key, len(key))
        iv_buf = ctypes.create_string_buffer(iv, len(iv))
        in_buf = ctypes.create_string_buffer(ciphertext, len(ciphertext))
        out_buf = ctypes.create_string_buffer(len(ciphertext))
        moved = ctypes.c_size_t(0)
        status = cc_crypt(
            1, 0, 0,
            ctypes.cast(key_buf, ctypes.c_void_p), len(key),
            ctypes.cast(iv_buf, ctypes.c_void_p),
            ctypes.cast(in_buf, ctypes.c_void_p), len(ciphertext),
            ctypes.cast(out_buf, ctypes.c_void_p), len(ciphertext),
            ctypes.byref(moved),
        )
        if status != 0:
            return None
        return remove_pkcs7_padding(out_buf.raw[: moved.value])

    return _decrypt


def _build_cryptography_decryptors() -> Tuple[
    Optional[Callable[[bytes, bytes, bytes], Optional[bytes]]],
    Optional[Callable[[bytes, bytes, bytes, bytes], Optional[bytes]]],
]:
    try:
        from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
        from cryptography.hazmat.primitives.ciphers.aead import AESGCM
    except ImportError:
        return None, None

    def _cbc(key: bytes, iv: bytes, ciphertext: bytes) -> Optional[bytes]:
        if not ciphertext or (len(ciphertext) % 16) != 0:
            return None
        try:
            cipher = Cipher(algorithms.AES(key), modes.CBC(iv))
            decryptor = cipher.decryptor()
            return remove_pkcs7_padding(decryptor.update(ciphertext) + decryptor.finalize())
        except Exception:
            return None

    def _gcm(key: bytes, nonce: bytes, ciphertext: bytes, tag: bytes) -> Optional[bytes]:
        try:
            return AESGCM(key).decrypt(nonce, ciphertext + tag, None)
        except Exception:
            return None

    return _cbc, _gcm


def _openssl_cbc_decrypt(key: bytes, iv: bytes, ciphertext: bytes) -> Optional[bytes]:
    if not ciphertext or (len(ciphertext) % 16) != 0:
        return None
    try:
        proc = subprocess.run(
            ["openssl", "enc", "-aes-128-cbc", "-d", "-K", key.hex(), "-iv", iv.hex(), "-nopad"],
            input=ciphertext,
            capture_output=True,
            timeout=5,
        )
        if proc.returncode != 0:
            return None
        return remove_pkcs7_padding(proc.stdout)
    except Exception:
        return None


def _windows_dpapi_unprotect(blob_in: bytes) -> bytes:
    class DATA_BLOB(ctypes.Structure):
        _fields_ = [("cbData", ctypes.c_uint32), ("pbData", ctypes.POINTER(ctypes.c_char))]

    buf = ctypes.create_string_buffer(blob_in, len(blob_in))
    in_blob = DATA_BLOB(len(blob_in), buf)
    out_blob = DATA_BLOB()
    crypt32 = ctypes.windll.crypt32  # type: ignore[attr-defined]
    kernel32 = ctypes.windll.kernel32  # type: ignore[attr-defined]
    if not crypt32.CryptUnprotectData(ctypes.byref(in_blob), None, None, None, None, 0x1, ctypes.byref(out_blob)):
        raise MigrationError("Windows DPAPI 解密失败。", "keychain_error")
    try:
        raw = ctypes.string_at(out_blob.pbData, out_blob.cbData)
        ctypes.memset(out_blob.pbData, 0, out_blob.cbData)
        return raw
    finally:
        kernel32.LocalFree(out_blob.pbData)


class EphemeralArcKeyVault:
    def __init__(
        self,
        arc_user_data_dir: Path,
        keychain_service: str = "Arc Safe Storage",
        keychain_account: str = "Arc",
        explicit_passphrase: Optional[str] = None,
    ) -> None:
        self.arc_user_data_dir = arc_user_data_dir
        self.keychain_service = keychain_service
        self.keychain_account = keychain_account
        self.explicit_passphrase = explicit_passphrase
        self._mac_cbc_key: Optional[bytearray] = None
        self._win_gcm_key: Optional[bytearray] = None
        self._unlocked = False

        cc_cbc = _build_macos_commoncrypto_cbc_decryptor()
        py_cbc, py_gcm = _build_cryptography_decryptors()
        self._cbc_decrypt = cc_cbc or py_cbc or _openssl_cbc_decrypt
        self._gcm_decrypt = py_gcm

    def unlock(self) -> None:
        if self._unlocked:
            return
        if self.explicit_passphrase is not None:
            derived = hashlib.pbkdf2_hmac(
                "sha1",
                self.explicit_passphrase.encode("utf-8"),
                CHROME_PBKDF2_SALT,
                CHROME_PBKDF2_ITERATIONS_MACOS,
                dklen=CHROME_AES128_KEY_LEN,
            )
            self._mac_cbc_key = bytearray(derived)
            self._unlocked = True
            return

        if sys.platform == "darwin":
            passphrase = self._fetch_macos_keychain_secret()
            try:
                derived = hashlib.pbkdf2_hmac(
                    "sha1",
                    bytes(passphrase),
                    CHROME_PBKDF2_SALT,
                    CHROME_PBKDF2_ITERATIONS_MACOS,
                    dklen=CHROME_AES128_KEY_LEN,
                )
            finally:
                for i in range(len(passphrase)):
                    passphrase[i] = 0
            self._mac_cbc_key = bytearray(derived)
            self._unlocked = True
            return

        if os.name == "nt":
            self._win_gcm_key = bytearray(self._fetch_windows_dpapi_key())
            self._unlocked = True
            return

        derived = hashlib.pbkdf2_hmac("sha1", b"peanuts", CHROME_PBKDF2_SALT, 1, dklen=CHROME_AES128_KEY_LEN)
        self._mac_cbc_key = bytearray(derived)
        self._unlocked = True

    def _fetch_macos_keychain_secret(self) -> bytearray:
        commands = [
            ["security", "find-generic-password", "-w", "-s", self.keychain_service, "-a", self.keychain_account],
            ["security", "find-generic-password", "-w", "-s", self.keychain_service],
        ]
        last_err = ""
        for cmd in commands:
            try:
                res = subprocess.run(cmd, capture_output=True, text=True, timeout=30)
            except subprocess.TimeoutExpired as exc:
                raise MigrationError(
                    f"等待 macOS 钥匙串授权超时：请在弹出的系统对话框中点击“允许”访问“{self.keychain_service}”。",
                    "keychain_timeout",
                ) from exc
            except FileNotFoundError as exc:
                raise MigrationError("未找到 macOS `security` 命令，无法读取钥匙串。", "keychain_unavailable") from exc

            if res.returncode == 0 and res.stdout.strip():
                return bytearray(res.stdout.strip().encode("utf-8"))
            last_err = (res.stderr or "").strip()
            lowered = last_err.lower()
            if "user canceled" in lowered or "denied" in lowered or "interaction not allowed" in lowered:
                raise MigrationError(
                    f"macOS 钥匙串访问被拒绝：请重新运行并在系统弹窗中点击“允许 (Allow)”访问“{self.keychain_service}”。",
                    "keychain_denied",
                )
        raise MigrationError(
            f"在 macOS 钥匙串中未找到“{self.keychain_service}”条目 ({last_err or 'not found'})。",
            "keychain_not_found",
        )

    def _fetch_windows_dpapi_key(self) -> bytes:
        local_state_path = self.arc_user_data_dir / "Local State"
        if not local_state_path.exists():
            raise MigrationError(f"未找到 Arc Local State 文件: {local_state_path}", "keychain_not_found")
        if local_state_path.stat().st_size > 16 * 1024 * 1024:
            raise MigrationError("Arc Local State 文件大小超出 16 MiB 安全上限。", "keychain_error")
        data = json.loads(local_state_path.read_text(encoding="utf-8"))
        enc_b64 = data.get("os_crypt", {}).get("encrypted_key")
        if not enc_b64:
            raise MigrationError("Arc Local State 中缺少 os_crypt.encrypted_key。", "keychain_not_found")
        import base64

        enc_bytes = base64.b64decode(enc_b64)
        if not enc_bytes.startswith(b"DPAPI"):
            raise MigrationError("未知的 Windows Local State 密钥格式（缺少 DPAPI 前缀）。", "keychain_error")
        unwrapped = _windows_dpapi_unprotect(enc_bytes[5:])
        if len(unwrapped) != 32:
            raise MigrationError(f"Windows Local State 解封后的密钥长度异常 ({len(unwrapped)} != 32)。", "keychain_error")
        return unwrapped

    def decrypt_cookie(self, host_key: str, plain_value: str, encrypted_value: bytes, db_version: int) -> str:
        ev = bytes(encrypted_value) if encrypted_value else b""
        if len(plain_value.encode("utf-8", errors="replace")) > MAX_SECRET_FIELD_BYTES or len(ev) > MAX_SECRET_FIELD_BYTES:
            raise MigrationError("Cookie field exceeds 1 MiB safety limit", "oversized_field")
        if plain_value and ev:
            raise MigrationError("Ambiguous cookie row has both plaintext and encrypted_value", "ambiguous_secret")
        if plain_value:
            return plain_value
        if not ev:
            return ""

        prefix = ev[:3]
        if prefix == b"v20":
            raise MigrationError("Windows App-Bound Encryption (v20) cookie", "v20_encryption")

        plaintext: Optional[bytes] = None
        if prefix in (b"v10", b"v11"):
            self.unlock()
            if self._win_gcm_key is not None and os.name == "nt" and self.explicit_passphrase is None:
                if self._gcm_decrypt is None:
                    raise MigrationError("Windows AES-256-GCM 解密需要安装 `pip install cryptography`。", "crypto_unavailable")
                if len(ev) < 3 + 12 + 16:
                    raise MigrationError("Truncated GCM cookie ciphertext", "decrypt_failed")
                plaintext = self._gcm_decrypt(bytes(self._win_gcm_key), ev[3:15], ev[15:-16], ev[-16:])
            else:
                if self._mac_cbc_key is None:
                    raise MigrationError("No AES-128-CBC key available", "decrypt_failed")
                plaintext = self._cbc_decrypt(bytes(self._mac_cbc_key), CHROME_CBC_IV, ev[3:])
        elif os.name == "nt" and ev.startswith(DPAPI_RAW_HEADER):
            plaintext = _windows_dpapi_unprotect(ev)
        else:
            raise MigrationError(f"Unsupported cookie encryption prefix: {prefix!r}", "decrypt_failed")

        if plaintext is None:
            raise MigrationError("Ciphertext authentication or PKCS#7 padding failed", "decrypt_failed")

        host_digest = hashlib.sha256(host_key.encode("utf-8")).digest()
        if db_version >= 24:
            if len(plaintext) < 32 or not hmac.compare_digest(plaintext[:32], host_digest):
                raise MigrationError("Chromium v24+ SHA-256 domain-binding hash mismatch", "domain_hash_mismatch")
            payload = plaintext[32:]
        else:
            payload = plaintext[32:] if (len(plaintext) >= 32 and hmac.compare_digest(plaintext[:32], host_digest)) else plaintext

        try:
            return payload.decode("utf-8")
        except UnicodeDecodeError as exc:
            raise MigrationError("Decrypted cookie value is not valid UTF-8", "decrypt_failed") from exc

    def forget(self) -> None:
        for buf in (self._mac_cbc_key, self._win_gcm_key):
            if buf is not None:
                for i in range(len(buf)):
                    buf[i] = 0
        self._mac_cbc_key = None
        self._win_gcm_key = None
        self._unlocked = False

    def __enter__(self) -> "EphemeralArcKeyVault":
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self.forget()


# ---------------------------------------------------------------------------
# Discovery: Arc Browser & Zen Browser
# ---------------------------------------------------------------------------

def default_arc_roots() -> List[Path]:
    home = Path.home()
    candidates: List[Path] = []
    if sys.platform == "darwin":
        candidates.append(home / "Library" / "Application Support" / "Arc")
    elif os.name == "nt":
        local_app_data = Path(os.environ.get("LOCALAPPDATA", str(home / "AppData" / "Local")))
        pkgs = local_app_data / "Packages"
        if pkgs.is_dir():
            for pkg in sorted(pkgs.iterdir(), key=lambda p: p.name.lower()):
                if pkg.is_dir() and pkg.name.lower().startswith("thebrowsercompany.arc_"):
                    candidates.append(pkg / "LocalCache" / "Local" / "Arc")
        candidates.append(local_app_data / "Arc")
    else:
        candidates.append(home / ".config" / "arc")
        candidates.append(home / ".config" / "Arc")
    return candidates


def resolve_arc_root(explicit_arc_path: Optional[str] = None) -> Path:
    if explicit_arc_path:
        p = Path(explicit_arc_path).expanduser().resolve()
        if (p / "User Data").is_dir():
            return p
        if p.name == "User Data" and p.is_dir():
            return p.parent
        if (p / "Default").is_dir():
            return p
        raise MigrationError(f"指定的 Arc 数据目录无效（未找到 User Data）: {p}", "arc_not_found")

    for candidate in default_arc_roots():
        if (candidate / "User Data").is_dir():
            return candidate
    checked = ", ".join(str(c) for c in default_arc_roots())
    raise MigrationError(f"未检测到本地 Arc 数据目录（已检查: {checked}）。可通过 --arc 指定。", "arc_not_found")


def parse_arc_sidebar_spaces(arc_root: Path) -> Dict[str, List[str]]:
    sidebar_path = arc_root / "StorableSidebar.json"
    spaces_by_profile: Dict[str, List[str]] = {}
    if not sidebar_path.is_file() or sidebar_path.is_symlink():
        return spaces_by_profile

    try:
        if sidebar_path.stat().st_size > MAX_SIDEBAR_BYTES:
            return spaces_by_profile
        raw = json.loads(sidebar_path.read_text(encoding="utf-8"))
    except Exception:
        return spaces_by_profile

    containers = raw.get("sidebar", {}).get("containers", [])
    if not isinstance(containers, list):
        return spaces_by_profile

    def _extract_space_objs(spaces_node: Any) -> List[Dict[str, Any]]:
        if isinstance(spaces_node, dict):
            return [v for v in spaces_node.values() if isinstance(v, dict)]
        if isinstance(spaces_node, list):
            return [v for v in spaces_node if isinstance(v, dict)]
        return []

    for container in containers:
        if not isinstance(container, dict) or "littleBrowser" in container or "spaces" not in container:
            continue
        for sp in _extract_space_objs(container["spaces"]):
            title = str(sp.get("title") or "").strip()
            prof = sp.get("profile")
            prof_dir = "Default"
            if isinstance(prof, dict):
                if "default" in prof:
                    prof_dir = "Default"
                elif "custom" in prof and isinstance(prof["custom"], dict):
                    custom = prof["custom"]
                    inner = custom.get("_0") if isinstance(custom.get("_0"), dict) else custom
                    basename = inner.get("directoryBasename") if isinstance(inner, dict) else None
                    if isinstance(basename, str) and basename.strip():
                        prof_dir = basename.strip()
            bucket = spaces_by_profile.setdefault(prof_dir, [])
            if title and title not in bucket:
                bucket.append(title)

    return spaces_by_profile


def _is_safe_child_dir(root: Path, candidate: Path) -> bool:
    try:
        resolved_root = root.resolve(strict=True)
        resolved_cand = candidate.resolve(strict=True)
        resolved_cand.relative_to(resolved_root)
        return resolved_cand != resolved_root and resolved_cand.is_dir()
    except Exception:
        return False


def discover_arc_profiles(arc_root: Path) -> List[ArcProfileInfo]:
    user_data = arc_root / "User Data" if (arc_root / "User Data").is_dir() else arc_root
    info_cache: Dict[str, Any] = {}
    local_state = user_data / "Local State"
    if local_state.is_file() and local_state.stat().st_size <= 16 * 1024 * 1024:
        try:
            ls_data = json.loads(local_state.read_text(encoding="utf-8"))
            info_cache = ls_data.get("profile", {}).get("info_cache", {}) or {}
        except Exception:
            info_cache = {}

    spaces_by_profile = parse_arc_sidebar_spaces(arc_root)
    candidates: List[Path] = []
    if _is_safe_child_dir(user_data, user_data / "Default"):
        candidates.append(user_data / "Default")
    for child in sorted(
        user_data.iterdir(),
        key=lambda p: [int(t) if t.isdigit() else t for t in re.split(r"(\d+)", p.name)],
    ):
        if child.name.startswith("Profile ") and _is_safe_child_dir(user_data, child):
            candidates.append(child)

    profiles: List[ArcProfileInfo] = []
    for prof_dir in candidates:
        cookie_db = next((prof_dir / rel for rel in ("Network/Cookies", "Cookies") if (prof_dir / rel).is_file()), None)
        if cookie_db is None:
            continue

        dir_name = prof_dir.name
        display_name = dir_name
        account_email = ""

        prefs_file = prof_dir / "Preferences"
        if prefs_file.is_file():
            try:
                prefs = json.loads(prefs_file.read_text(encoding="utf-8"))
                acc = prefs.get("account_info")
                if isinstance(acc, list) and acc and isinstance(acc[0], dict):
                    account_email = str(acc[0].get("email") or "").strip()
                p_name = prefs.get("profile", {}).get("name")
                if isinstance(p_name, str) and p_name.strip():
                    display_name = p_name.strip()
            except Exception:
                pass

        cached_meta = info_cache.get(dir_name)
        if isinstance(cached_meta, dict):
            c_name = cached_meta.get("name")
            if isinstance(c_name, str) and c_name.strip():
                display_name = c_name.strip()
            c_user = cached_meta.get("user_name")
            if not account_email and isinstance(c_user, str) and c_user.strip():
                account_email = c_user.strip()

        total_rows = 0
        encrypted_rows = 0
        try:
            with SQLiteSnapshot(cookie_db) as snap_db:
                conn = SQLiteSnapshot.connect_readonly(snap_db)
                try:
                    cur = conn.cursor()
                    cur.execute(
                        "SELECT COUNT(*), SUM(CASE WHEN LENGTH(encrypted_value) > 0 AND (value IS NULL OR value = '') THEN 1 ELSE 0 END) FROM cookies"
                    )
                    row = cur.fetchone()
                    if row:
                        total_rows = int(row[0] or 0)
                        encrypted_rows = int(row[1] or 0)
                finally:
                    conn.close()
        except Exception:
            pass

        profiles.append(
            ArcProfileInfo(
                dir_name=dir_name,
                display_name=display_name,
                account_email=account_email,
                profile_dir=prof_dir,
                cookies_db_path=cookie_db,
                space_names=spaces_by_profile.get(dir_name, []),
                total_rows=total_rows,
                encrypted_rows=encrypted_rows,
            )
        )

    if not profiles:
        raise MigrationError(f"在 {user_data} 下未找到任何包含 Cookies 数据库的 Arc Profile。", "arc_empty")
    return profiles


def default_zen_roots() -> List[Path]:
    home = Path.home()
    roots: List[Path] = []
    if sys.platform == "darwin":
        roots.append(home / "Library" / "Application Support" / "zen")
    elif os.name == "nt":
        appdata = Path(os.environ.get("APPDATA", str(home / "AppData" / "Roaming")))
        roots.append(appdata / "zen")
    else:
        roots.append(home / ".zen")
        xdg = Path(os.environ.get("XDG_CONFIG_HOME", str(home / ".config")))
        roots.append(xdg / "zen")
        roots.append(home / ".var" / "app" / "app.zen_browser.zen" / ".zen")
        roots.append(home / ".var" / "app" / "app.zen_browser.zen" / "config" / "zen")
    return roots


def read_zen_containers_detail(containers_path: Path) -> Tuple[List[ZenContainerInfo], Set[int], int]:
    if not containers_path.is_file():
        return [], set(), 0
    try:
        data = json.loads(containers_path.read_text(encoding="utf-8"))
    except Exception:
        return [], set(), 0

    out: List[ZenContainerInfo] = []
    reserved_ids: Set[int] = set()
    l10n_defaults = {
        "user-context-personal": "Personal",
        "user-context-work": "Work",
        "user-context-banking": "Banking",
        "user-context-shopping": "Shopping",
    }
    for ident in data.get("identities", []):
        if not isinstance(ident, dict):
            continue
        cid = int(ident.get("userContextId") or 0)
        if cid <= 0:
            continue
        reserved_ids.add(cid)
        public = bool(ident.get("public", True))
        if not public:
            continue
        name = str(ident.get("name") or "").strip()
        if not name:
            l10n = str(ident.get("l10nId") or ident.get("l10nID") or "").strip()
            name = l10n_defaults.get(l10n, f"Container {cid}")
        out.append(
            ZenContainerInfo(
                user_context_id=cid,
                name=name,
                icon=str(ident.get("icon") or "circle"),
                color=str(ident.get("color") or "blue"),
                public=public,
            )
        )

    bounded_existing = [cid for cid in reserved_ids if cid < 0x7FFFFFFF]
    raw_last = int(data.get("lastUserContextId") or 0)
    if raw_last >= 0x7FFFFFFF:
        raw_last = 0
    last_id = max([raw_last, 0, *bounded_existing])
    return out, reserved_ids, last_id


def read_zen_containers(containers_path: Path) -> List[ZenContainerInfo]:
    return read_zen_containers_detail(containers_path)[0]


def read_zen_workspaces(profile_dir: Path) -> List[ZenWorkspaceInfo]:
    sessions_path = profile_dir / "zen-sessions.jsonlz4"
    workspaces: List[ZenWorkspaceInfo] = []
    if sessions_path.is_file():
        try:
            raw_json = decompress_mozlz4(sessions_path.read_bytes())
            sess = json.loads(raw_json.decode("utf-8"))
            for sp in sess.get("spaces", []):
                if not isinstance(sp, dict):
                    continue
                name = str(sp.get("name") or "").strip()
                uuid = str(sp.get("uuid") or "").strip()
                cid = int(sp.get("containerTabId") or 0)
                if name or uuid:
                    workspaces.append(ZenWorkspaceInfo(uuid=uuid, name=name, container_tab_id=cid))
            if workspaces:
                return workspaces
        except Exception:
            pass

    places_db = profile_dir / "places.sqlite"
    if places_db.is_file():
        try:
            with SQLiteSnapshot(places_db) as snap:
                conn = SQLiteSnapshot.connect_readonly(snap)
                try:
                    cur = conn.cursor()
                    cur.execute("SELECT uuid, name, container_id FROM zen_workspaces")
                    for uuid, name, cid in cur.fetchall():
                        workspaces.append(
                            ZenWorkspaceInfo(uuid=str(uuid or ""), name=str(name or "").strip(), container_tab_id=int(cid or 0))
                        )
                finally:
                    conn.close()
        except Exception:
            pass
    return workspaces


def inspect_zen_cookie_schema_version(cookies_db_path: Path) -> int:
    if not cookies_db_path.is_file():
        return 16
    try:
        with SQLiteSnapshot(cookies_db_path) as snap:
            conn = SQLiteSnapshot.connect_readonly(snap)
            try:
                cur = conn.cursor()
                cur.execute("PRAGMA user_version")
                row = cur.fetchone()
                ver = int(row[0]) if row and row[0] else 0
                if ver > 0:
                    return ver
                cur.execute("PRAGMA table_info(moz_cookies)")
                cols = {r[1] for r in cur.fetchall()}
                if "updateTime" in cols:
                    return 16
                if "isPartitionedAttributeSet" in cols:
                    return 14
                return 12
            finally:
                conn.close()
    except Exception:
        return 16


def _build_zen_profile_info(name: str, path: Path, is_default: bool) -> ZenProfileInfo:
    cookies_db = path / "cookies.sqlite"
    containers_path = path / "containers.json"
    sessions_path = path / "zen-sessions.jsonlz4"
    public_containers, reserved_ids, last_id = read_zen_containers_detail(containers_path)
    return ZenProfileInfo(
        name=name,
        path=path,
        is_default=is_default,
        cookies_db_path=cookies_db,
        containers_path=containers_path,
        sessions_path=sessions_path,
        schema_version=inspect_zen_cookie_schema_version(cookies_db),
        containers=public_containers,
        all_reserved_context_ids=reserved_ids,
        last_user_context_id=last_id,
        workspaces=read_zen_workspaces(path),
    )


def discover_zen_profiles(explicit_zen_path: Optional[str] = None) -> List[ZenProfileInfo]:
    if explicit_zen_path:
        p = Path(explicit_zen_path).expanduser().resolve()
        if p.is_dir() and not (p / "profiles.ini").is_file() and not (p / "installs.ini").is_file():
            return [_build_zen_profile_info(p.name, p, True)]
        if p.is_dir():
            return _parse_zen_root(p)
        raise MigrationError(f"指定的 Zen 路径无效: {p}", "zen_not_found")

    for root in default_zen_roots():
        if root.is_dir():
            found = _parse_zen_root(root)
            if found:
                return found

    checked = ", ".join(str(r) for r in default_zen_roots())
    raise MigrationError(
        f"未检测到本地 Zen 浏览器配置目录（已检查: {checked}）。请先启动并退出一次 Zen，或通过 --zen 指定 Profile 目录。",
        "zen_not_found",
    )


def _parse_zen_root(zen_root: Path) -> List[ZenProfileInfo]:
    installs_ini = zen_root / "installs.ini"
    ini_path = zen_root / "profiles.ini"
    install_defaults: List[Path] = []
    profiles: List[ZenProfileInfo] = []

    if installs_ini.is_file():
        icp = configparser.RawConfigParser()
        icp.read(installs_ini, encoding="utf-8")
        for sec in icp.sections():
            if icp.has_option(sec, "Default"):
                rel = icp.get(sec, "Default").strip()
                if rel:
                    p = (zen_root / rel).resolve()
                    if p not in install_defaults:
                        install_defaults.append(p)

    if ini_path.is_file():
        cp = configparser.RawConfigParser()
        cp.read(ini_path, encoding="utf-8")
        for sec in cp.sections():
            if sec.startswith("Install") and cp.has_option(sec, "Default"):
                rel = cp.get(sec, "Default").strip()
                if rel:
                    p = (zen_root / rel).resolve()
                    if p not in install_defaults:
                        install_defaults.append(p)

        for sec in cp.sections():
            if not sec.startswith("Profile") or not cp.has_option(sec, "Path"):
                continue
            raw_path = cp.get(sec, "Path").strip()
            is_rel = cp.get(sec, "IsRelative", fallback="1").strip() == "1"
            prof_path = (zen_root / raw_path).resolve() if is_rel else Path(raw_path).expanduser().resolve()
            if not prof_path.is_dir():
                continue
            name = cp.get(sec, "Name", fallback=prof_path.name).strip()
            is_def = (prof_path in install_defaults) or (
                not install_defaults and cp.get(sec, "Default", fallback="0").strip() == "1"
            )
            profiles.append(_build_zen_profile_info(name, prof_path, is_def))

    if not profiles:
        profiles_dir = zen_root / "Profiles"
        scan_dir = profiles_dir if profiles_dir.is_dir() else zen_root
        for child in sorted(scan_dir.iterdir()):
            if child.is_dir() and (
                (child / "prefs.js").is_file()
                or (child / "cookies.sqlite").is_file()
                or (child / "zen-sessions.jsonlz4").is_file()
            ):
                profiles.append(_build_zen_profile_info(child.name, child.resolve(), len(profiles) == 0))

    defaults = [p for p in profiles if p.is_default]
    if len(defaults) > 1:
        best_def = max(
            defaults,
            key=lambda p: (
                "release" in p.name.lower(),
                p.sessions_path.is_file(),
                p.sessions_path.stat().st_mtime if p.sessions_path.is_file() else 0.0,
            ),
        )
        for p in profiles:
            p.is_default = (p.path == best_def.path)
    elif profiles and not defaults:
        best = max(
            profiles,
            key=lambda p: (
                p.sessions_path.is_file(),
                p.cookies_db_path.stat().st_mtime if p.cookies_db_path.is_file() else 0.0,
            ),
        )
        best.is_default = True

    profiles.sort(key=lambda p: (not p.is_default, p.name))
    return profiles


# ---------------------------------------------------------------------------
# Arc Profile <-> Zen Container (userContextId) Correlation & Provisioning
# ---------------------------------------------------------------------------

def build_profile_mappings(
    arc_profiles: Sequence[ArcProfileInfo],
    zen_profile: ZenProfileInfo,
    explicit_map: Optional[Dict[str, int]] = None,
    single_container: Optional[int] = None,
    auto_create_containers: bool = True,
) -> List[ProfileMapping]:
    explicit_map = explicit_map or {}
    containers_by_id = {c.user_context_id: c for c in zen_profile.containers}
    containers_by_lower_name = {c.name.lower(): c for c in zen_profile.containers}
    workspaces_by_lower_name: Dict[str, List[ZenWorkspaceInfo]] = {}
    for ws in zen_profile.workspaces:
        if ws.name:
            workspaces_by_lower_name.setdefault(ws.name.lower(), []).append(ws)

    reserved_ids = set(zen_profile.all_reserved_context_ids)
    next_new_cid = max(zen_profile.last_user_context_id, 0) + 1
    used_cids: Set[int] = set()
    mappings: List[ProfileMapping] = []

    for arc_prof in arc_profiles:
        if single_container is not None:
            cname = "Default (无容器)" if single_container == 0 else containers_by_id.get(
                single_container, ZenContainerInfo(single_container, f"Container {single_container}")
            ).name
            mappings.append(
                ProfileMapping(
                    arc_dir_name=arc_prof.dir_name,
                    arc_display_name=arc_prof.display_name,
                    arc_spaces=list(arc_prof.space_names),
                    user_context_id=single_container,
                    container_name=cname,
                    match_reason="--single-container 参数指定",
                    needs_container_creation=(single_container > 0 and single_container not in containers_by_id),
                )
            )
            continue

        matched_explicit = next(
            (val for key, val in explicit_map.items() if key.lower() in (arc_prof.dir_name.lower(), arc_prof.display_name.lower())),
            None,
        )
        if matched_explicit is not None:
            cname = (
                "Default (无容器)"
                if matched_explicit == 0
                else containers_by_id.get(matched_explicit, ZenContainerInfo(matched_explicit, arc_prof.display_name)).name
            )
            mappings.append(
                ProfileMapping(
                    arc_dir_name=arc_prof.dir_name,
                    arc_display_name=arc_prof.display_name,
                    arc_spaces=list(arc_prof.space_names),
                    user_context_id=matched_explicit,
                    container_name=cname,
                    match_reason="--container-map 手动映射",
                    needs_container_creation=(matched_explicit > 0 and matched_explicit not in containers_by_id),
                )
            )
            used_cids.add(matched_explicit)
            continue

        if arc_prof.dir_name == "Default":
            mappings.append(
                ProfileMapping(
                    arc_dir_name=arc_prof.dir_name,
                    arc_display_name=arc_prof.display_name,
                    arc_spaces=list(arc_prof.space_names),
                    user_context_id=0,
                    container_name="Default (主空间/无容器)",
                    match_reason="主配置默认映射 (与 Zen 1.24b+ ArcProfileMigrator 一致)",
                )
            )
            used_cids.add(0)
            continue

        ws_cid_counts: Dict[int, int] = {}
        for sp_name in arc_prof.space_names:
            for ws in workspaces_by_lower_name.get(sp_name.lower(), []):
                if ws.container_tab_id > 0:
                    ws_cid_counts[ws.container_tab_id] = ws_cid_counts.get(ws.container_tab_id, 0) + 1
        if ws_cid_counts:
            best_cid = max(ws_cid_counts.items(), key=lambda kv: (kv[1], kv[0]))[0]
            cname = containers_by_id.get(best_cid, ZenContainerInfo(best_cid, arc_prof.display_name)).name
            mappings.append(
                ProfileMapping(
                    arc_dir_name=arc_prof.dir_name,
                    arc_display_name=arc_prof.display_name,
                    arc_spaces=list(arc_prof.space_names),
                    user_context_id=best_cid,
                    container_name=cname,
                    match_reason=f"通过 Zen 已导入的 Space 自动关联容器 #{best_cid}",
                    needs_container_creation=(best_cid not in containers_by_id),
                )
            )
            used_cids.add(best_cid)
            continue

        matched_container = (
            containers_by_lower_name.get(arc_prof.display_name.lower())
            or containers_by_lower_name.get(arc_prof.dir_name.lower())
        )
        if matched_container and matched_container.user_context_id not in used_cids:
            mappings.append(
                ProfileMapping(
                    arc_dir_name=arc_prof.dir_name,
                    arc_display_name=arc_prof.display_name,
                    arc_spaces=list(arc_prof.space_names),
                    user_context_id=matched_container.user_context_id,
                    container_name=matched_container.name,
                    match_reason=f"匹配 Zen 同名容器“{matched_container.name}”",
                )
            )
            used_cids.add(matched_container.user_context_id)
            continue

        if auto_create_containers:
            while next_new_cid in reserved_ids or next_new_cid in used_cids:
                next_new_cid += 1
            cid = next_new_cid
            next_new_cid += 1
            cname = (
                arc_prof.display_name
                if arc_prof.display_name and arc_prof.display_name != arc_prof.dir_name
                else f"Arc {arc_prof.dir_name}"
            )
            mappings.append(
                ProfileMapping(
                    arc_dir_name=arc_prof.dir_name,
                    arc_display_name=arc_prof.display_name,
                    arc_spaces=list(arc_prof.space_names),
                    user_context_id=cid,
                    container_name=cname,
                    match_reason=f"自动新建独立 Zen 容器 #{cid}（隔离多账号登录态）",
                    needs_container_creation=True,
                )
            )
            used_cids.add(cid)
        else:
            mappings.append(
                ProfileMapping(
                    arc_dir_name=arc_prof.dir_name,
                    arc_display_name=arc_prof.display_name,
                    arc_spaces=list(arc_prof.space_names),
                    user_context_id=0,
                    container_name="Default (主空间/无容器)",
                    match_reason="未开启自动建容器，合并至主容器",
                )
            )

    return mappings


def ensure_zen_containers_written(containers_path: Path, mappings: Sequence[ProfileMapping]) -> List[ZenContainerInfo]:
    needed = [m for m in mappings if m.needs_container_creation and m.user_context_id > 0]
    if not needed:
        return []

    if containers_path.is_file():
        data = json.loads(containers_path.read_text(encoding="utf-8"))
    else:
        data = {"version": 5, "lastUserContextId": 0, "identities": []}

    identities = data.setdefault("identities", [])
    existing_all_ids = {int(i.get("userContextId") or 0) for i in identities if isinstance(i, dict)}
    existing_public_ids = {
        int(i.get("userContextId") or 0) for i in identities if isinstance(i, dict) and bool(i.get("public", True))
    }
    bounded_existing = [cid for cid in existing_all_ids if cid < 0x7FFFFFFF]
    raw_last = int(data.get("lastUserContextId") or 0)
    if raw_last >= 0x7FFFFFFF:
        raw_last = 0
    last_id = max([raw_last, 0, *bounded_existing])

    created: List[ZenContainerInfo] = []
    for idx, m in enumerate(needed):
        if m.user_context_id in existing_public_ids:
            continue
        icon, color = CONTAINER_PALETTE[(m.user_context_id + idx) % len(CONTAINER_PALETTE)]
        if m.user_context_id in existing_all_ids:
            for ident in identities:
                if isinstance(ident, dict) and int(ident.get("userContextId") or 0) == m.user_context_id:
                    ident.update({"public": True, "icon": icon, "color": color, "name": m.container_name})
                    break
        else:
            identities.append(
                {"userContextId": m.user_context_id, "public": True, "icon": icon, "color": color, "name": m.container_name}
            )
            existing_all_ids.add(m.user_context_id)
        existing_public_ids.add(m.user_context_id)
        if m.user_context_id < 0x7FFFFFFF:
            last_id = max(last_id, m.user_context_id)
        created.append(ZenContainerInfo(user_context_id=m.user_context_id, name=m.container_name, icon=icon, color=color, public=True))

    data["lastUserContextId"] = last_id
    tmp_path = containers_path.with_suffix(".json.tmp")
    tmp_path.write_text(json.dumps(data, ensure_ascii=False, separators=(",", ":")), encoding="utf-8")
    os.replace(tmp_path, containers_path)
    return created


# ---------------------------------------------------------------------------
# Process Guard (POSIX SIGTERM without osascript), Backup & Rollback Engine
# ---------------------------------------------------------------------------

def _find_zen_main_pids() -> List[int]:
    pids: List[int] = []
    try:
        if sys.platform == "darwin":
            res = subprocess.run(["ps", "-ax", "-o", "pid=,comm="], capture_output=True, text=True, timeout=3)
            if res.returncode == 0:
                for line in res.stdout.splitlines():
                    parts = line.strip().split(None, 1)
                    if len(parts) == 2 and parts[1].endswith("/Zen.app/Contents/MacOS/zen"):
                        pids.append(int(parts[0]))
        elif os.name != "nt":
            res = subprocess.run(["pgrep", "-x", "zen"], capture_output=True, text=True, timeout=3)
            if res.returncode == 0:
                pids.extend(int(x) for x in res.stdout.split() if x.isdigit())
    except Exception:
        pass
    return pids


def is_zen_running(zen_profile_path: Optional[Path] = None) -> bool:
    if zen_profile_path is not None:
        lock_symlink = zen_profile_path / "lock"
        if lock_symlink.is_symlink():
            try:
                target = os.readlink(lock_symlink)
                if ":+" in target:
                    os.kill(int(target.split(":+", 1)[1]), 0)
                    return True
            except (ValueError, OSError):
                pass
        try:
            resolved_prof = zen_profile_path.expanduser().resolve()
            in_default_root = any(
                resolved_prof == root.expanduser().resolve()
                or root.expanduser().resolve() in resolved_prof.parents
                for root in default_zen_roots()
            )
            if not in_default_root:
                return False
        except OSError:
            pass

    if os.name == "nt":
        try:
            res = subprocess.run(["tasklist", "/FI", "IMAGENAME eq zen.exe", "/NH"], capture_output=True, text=True, timeout=5)
            return "zen.exe" in (res.stdout or "").lower()
        except Exception:
            return False

    return bool(_find_zen_main_pids())


def quit_zen_gracefully(zen_profile_path: Optional[Path] = None, timeout_sec: float = 12.0) -> None:
    if os.name == "nt":
        subprocess.run(["taskkill", "/IM", "zen.exe"], capture_output=True, timeout=5)
    else:
        for pid in _find_zen_main_pids():
            try:
                os.kill(pid, signal.SIGTERM)
            except OSError:
                pass

    deadline = time.monotonic() + timeout_sec
    while time.monotonic() < deadline:
        if not is_zen_running(zen_profile_path):
            return
        time.sleep(0.35)
    raise MigrationError("等待 Zen 进程退出超时，请手动关闭 Zen 浏览器后重试。", "zen_running")


def create_zen_backup(zen_profile: ZenProfileInfo) -> Path:
    stamp = dt.datetime.now().strftime("%Y%m%d-%H%M%S")
    backups_root = zen_profile.path / "arc2zen-cookie-backups"
    backup_dir = backups_root / f"backup-{stamp}"
    backup_dir.mkdir(parents=True, exist_ok=True)
    if os.name != "nt":
        backups_root.chmod(0o700)
        backup_dir.chmod(0o700)

    backed_up_files: List[Dict[str, Any]] = []
    for rel in ("cookies.sqlite", "cookies.sqlite-wal", "cookies.sqlite-shm", "containers.json"):
        src = zen_profile.path / rel
        if src.is_file():
            dst = backup_dir / rel
            shutil.copy2(src, dst)
            if os.name != "nt":
                dst.chmod(0o600)
            digest = hashlib.sha256(dst.read_bytes()).hexdigest()
            backed_up_files.append({"name": rel, "existed": True, "sha256": digest, "size": dst.stat().st_size})
        else:
            backed_up_files.append({"name": rel, "existed": False})

    manifest = {
        "tool": "arc2zen_cookies",
        "version": TOOL_VERSION,
        "created_at": dt.datetime.now(dt.timezone.utc).isoformat(),
        "zen_profile_path": str(zen_profile.path),
        "files": backed_up_files,
    }
    manifest_path = backup_dir / "manifest.json"
    manifest_path.write_text(json.dumps(manifest, indent=2, ensure_ascii=False), encoding="utf-8")
    if os.name != "nt":
        manifest_path.chmod(0o600)
    return backup_dir


def list_zen_backups(zen_profile: ZenProfileInfo) -> List[Path]:
    backups_root = zen_profile.path / "arc2zen-cookie-backups"
    if not backups_root.is_dir():
        return []
    return sorted([d for d in backups_root.iterdir() if d.is_dir() and (d / "manifest.json").is_file()], reverse=True)


def rollback_zen_backup(zen_profile: ZenProfileInfo, backup_dir: Optional[Path] = None, quit_zen: bool = False) -> Path:
    if is_zen_running(zen_profile.path):
        if quit_zen:
            quit_zen_gracefully(zen_profile.path)
        else:
            raise MigrationError("Zen 浏览器正在运行！回滚前请先退出 Zen（或附加 --quit-zen）。", "zen_running")

    candidates = list_zen_backups(zen_profile)
    if backup_dir is None:
        if not candidates:
            raise MigrationError(f"在 {zen_profile.path} 下未找到任何可回滚的 Cookie 备份。", "backup_not_found")
        backup_dir = candidates[0]

    manifest_path = backup_dir / "manifest.json"
    if not manifest_path.is_file():
        raise MigrationError(f"无效的备份目录（缺少 manifest.json）: {backup_dir}", "backup_invalid")

    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    for entry in manifest.get("files", []):
        rel = entry["name"]
        dst = zen_profile.path / rel
        if entry.get("existed"):
            src = backup_dir / rel
            if not src.is_file() or hashlib.sha256(src.read_bytes()).hexdigest() != entry.get("sha256"):
                raise MigrationError(f"备份文件缺失或 SHA-256 校验失败: {src}", "backup_corrupt")
            tmp_dst = zen_profile.path / f".{rel}.restore-tmp"
            shutil.copy2(src, tmp_dst)
            if os.name != "nt":
                tmp_dst.chmod(0o600)
            os.replace(tmp_dst, dst)
        else:
            dst.unlink(missing_ok=True)
    return backup_dir


# ---------------------------------------------------------------------------
# Cookie Extraction, Validation, Conversion & Staged SQLite Commit
# ---------------------------------------------------------------------------

def validate_cookie_record(host_key: str, name: str, value: str, path: str, is_secure: int) -> bool:
    if not host_key or (not name and not value):
        return False
    if len(host_key) > 255 or len(name) > 4096 or len(value) > 65536:
        return False
    if any(ord(ch) < 0x20 or ord(ch) == 0x7F for ch in host_key + name + path):
        return False
    if any((ord(ch) < 0x20 and ch != "\t") or ord(ch) == 0x7F for ch in value):
        return False
    if any(sep in name for sep in ("=", ";", " ", "\t")) or any(sep in host_key for sep in ("/", "?", "#", "\\", " ", "*")):
        return False
    if not compute_base_domain(host_key):
        return False
    if name.startswith("__Secure-") and not is_secure:
        return False
    if name.startswith("__Host-") and (not is_secure or path != "/" or host_key.startswith(".")):
        return False
    return True


def chromium_utc_to_unix_us(chromium_ts: int) -> int:
    if not chromium_ts or chromium_ts <= CHROMIUM_EPOCH_OFFSET_US:
        return int(time.time() * 1_000_000)
    return int(chromium_ts - CHROMIUM_EPOCH_OFFSET_US)


def read_and_convert_arc_profile_cookies(
    arc_prof: ArcProfileInfo,
    mapping: ProfileMapping,
    vault: EphemeralArcKeyVault,
    *,
    now_us: int,
    domain_filters: Sequence[str] = (),
    exclude_domain_filters: Sequence[str] = (),
    allowed_base_domains: Optional[Set[str]] = None,
    include_session: bool = False,
    session_ttl_hours: float = 24.0,
    partitioned_mode: str = "convert",
) -> Tuple[List[ConvertedCookie], ProfileImportStats]:
    stats = ProfileImportStats(
        arc_profile=arc_prof.dir_name,
        arc_display_name=arc_prof.display_name,
        user_context_id=mapping.user_context_id,
        container_name=mapping.container_name,
    )
    converted: List[ConvertedCookie] = []

    with SQLiteSnapshot(arc_prof.cookies_db_path) as snap_db:
        conn = SQLiteSnapshot.connect_readonly(snap_db)
        try:
            cur = conn.cursor()
            cur.execute("PRAGMA quick_check")
            qc = cur.fetchone()
            if not qc or str(qc[0]).lower() != "ok":
                raise MigrationError(f"Arc Cookies 数据库完整性检查未通过 ({arc_prof.dir_name})", "db_corrupt")

            db_version = 0
            try:
                cur.execute("SELECT CAST(value AS INTEGER) FROM meta WHERE key = 'version'")
                vrow = cur.fetchone()
                if vrow and vrow[0] is not None:
                    db_version = int(vrow[0])
            except Exception:
                db_version = 0

            cur.execute("PRAGMA table_info(cookies)")
            avail_cols = {r[1] for r in cur.fetchall()}

            def _col_expr(col_name: str, fallback_sql: str) -> str:
                return col_name if col_name in avail_cols else f"{fallback_sql} AS {col_name}"

            persist_expr = (
                "has_expires"
                if "has_expires" in avail_cols
                else ("is_persistent" if "is_persistent" in avail_cols else "CASE WHEN expires_utc > 0 THEN 1 ELSE 0 END")
            )
            samesite_expr = "samesite" if "samesite" in avail_cols else ("firstpartyonly" if "firstpartyonly" in avail_cols else "-1")

            cur.execute(
                f"""
                SELECT
                    host_key, name, value, encrypted_value, path, expires_utc,
                    is_secure, is_httponly, creation_utc, last_access_utc,
                    {persist_expr} AS has_expires,
                    {samesite_expr} AS samesite,
                    {_col_expr("source_scheme", "0")},
                    {_col_expr("last_update_utc", "creation_utc")},
                    {_col_expr("top_frame_site_key", "''")}
                FROM cookies
                ORDER BY host_key, name, path
                """
            )
            rows = cur.fetchall()
        finally:
            conn.close()

    stats.read_total = len(rows)
    now_ms = now_us // 1000

    for (
        host_key, name, plain_val, enc_val, raw_path, expires_utc,
        is_secure, is_httponly, creation_utc, last_access_utc,
        has_expires, samesite, source_scheme, last_update_utc, top_frame_site_key,
    ) in rows:
        host_str = str(host_key or "").strip().lower()
        name_str = str(name or "")
        path_str = str(raw_path or "/")
        if not path_str.startswith("/"):
            path_str = "/" + path_str

        base_dom = compute_base_domain(host_str)
        if allowed_base_domains is not None and base_dom not in allowed_base_domains:
            stats.skipped_domain_filter += 1
            continue
        if not domain_matches_filter(host_str, domain_filters, exclude_domain_filters):
            stats.skipped_domain_filter += 1
            continue

        is_session = (int(has_expires if has_expires is not None else 1) == 0) or (int(expires_utc or 0) <= 0)
        if is_session:
            if not include_session:
                stats.skipped_session += 1
                continue
            expiry_ms = now_ms + int(session_ttl_hours * 3600 * 1000)
            expiry_sec = expiry_ms // 1000
        else:
            raw_exp_us = int(expires_utc) - CHROMIUM_EPOCH_OFFSET_US
            if raw_exp_us <= now_us:
                stats.skipped_expired += 1
                continue
            expiry_ms = min(MAX_UNIX_MILLIS, raw_exp_us // 1000)
            expiry_sec = min(MAX_UNIX_SECONDS, raw_exp_us // 1_000_000)
            if expiry_ms <= now_ms:
                stats.skipped_expired += 1
                continue

        top_site = str(top_frame_site_key or "").strip()
        encoded_pk: Optional[str] = None
        is_partitioned = 0
        if top_site:
            if partitioned_mode == "skip":
                stats.skipped_partitioned += 1
                continue
            encoded_pk = format_gecko_partition_key(top_site)
            if encoded_pk is None:
                stats.skipped_partitioned += 1
                continue
            is_partitioned = 1

        try:
            decrypted_val = vault.decrypt_cookie(
                host_str, str(plain_val or ""), bytes(enc_val) if enc_val is not None else b"", db_version
            )
        except MigrationError as exc:
            if exc.code == "v20_encryption":
                stats.v20_unsupported += 1
            elif exc.code in ("oversized_field", "ambiguous_secret"):
                stats.skipped_invalid += 1
            else:
                stats.decrypt_failed += 1
            continue

        sec_int = 1 if int(is_secure or 0) else 0
        http_int = 1 if int(is_httponly or 0) else 0
        if not validate_cookie_record(host_str, name_str, decrypted_val, path_str, sec_int):
            stats.skipped_invalid += 1
            continue

        ss_in = int(samesite if samesite is not None else -1)
        clean_host = strip_brackets_and_dots(host_str)
        is_local = clean_host in ("localhost", "127.0.0.1", "::1")
        if ss_in == 0:
            ss_modern, ss_legacy, raw_ss = (0, 0, 0) if (sec_int == 1 or is_local) else (GECKO_SAMESITE_UNSET, 1, 0)
        elif ss_in == 2:
            ss_modern, ss_legacy, raw_ss = 2, 2, 2
        elif ss_in == 1:
            ss_modern, ss_legacy, raw_ss = 1, 1, 1
        else:
            ss_modern, ss_legacy, raw_ss = GECKO_SAMESITE_UNSET, 1, 0

        src_scheme = int(source_scheme or 0)
        scheme_map = 2 if src_scheme == 2 else (1 if src_scheme == 1 else (2 if sec_int else 0))

        c_us = chromium_utc_to_unix_us(int(creation_utc or 0))
        la_us = chromium_utc_to_unix_us(int(last_access_utc or creation_utc or 0))
        up_us = chromium_utc_to_unix_us(int(last_update_utc or creation_utc or 0))

        converted.append(
            ConvertedCookie(
                origin_attributes=build_origin_attributes(mapping.user_context_id, encoded_pk),
                name=name_str,
                value=decrypted_val,
                host=host_str,
                base_domain=base_dom,
                path=path_str,
                expiry_sec=expiry_sec,
                expiry_ms=expiry_ms,
                last_accessed_us=la_us,
                creation_time_us=c_us,
                update_time_us=up_us,
                is_secure=sec_int,
                is_httponly=http_int,
                same_site_modern=ss_modern,
                same_site_legacy=ss_legacy,
                raw_same_site=raw_ss,
                scheme_map=scheme_map,
                is_partitioned=is_partitioned,
                source_profile=arc_prof.dir_name,
            )
        )

    return converted, stats


def _ensure_moz_cookies_initialized(conn: sqlite3.Connection) -> int:
    cur = conn.cursor()
    cur.execute("SELECT name FROM sqlite_master WHERE type='table' AND name='moz_cookies'")
    if cur.fetchone() is None:
        cur.executescript(
            """
            PRAGMA journal_mode = WAL;
            PRAGMA user_version = 16;
            CREATE TABLE moz_cookies (
                id INTEGER PRIMARY KEY,
                originAttributes TEXT NOT NULL DEFAULT '',
                name TEXT,
                value TEXT,
                host TEXT,
                path TEXT,
                expiry INTEGER,
                lastAccessed INTEGER,
                creationTime INTEGER,
                isSecure INTEGER,
                isHttpOnly INTEGER,
                inBrowserElement INTEGER DEFAULT 0,
                sameSite INTEGER DEFAULT 0,
                schemeMap INTEGER DEFAULT 0,
                isPartitionedAttributeSet INTEGER DEFAULT 0,
                updateTime INTEGER,
                CONSTRAINT moz_uniqueid UNIQUE (name, host, path, originAttributes)
            );
            """
        )
        return 16

    cur.execute("PRAGMA user_version")
    row = cur.fetchone()
    ver = int(row[0]) if row and row[0] else 0
    if ver > 0:
        return ver
    cur.execute("PRAGMA table_info(moz_cookies)")
    cols = {r[1] for r in cur.fetchall()}
    return 16 if "updateTime" in cols else (14 if "isPartitionedAttributeSet" in cols else 12)


def apply_cookies_to_zen(
    zen_profile: ZenProfileInfo,
    batches: Sequence[Tuple[List[ConvertedCookie], ProfileImportStats]],
    *,
    conflict_policy: str = "newer",
    dry_run: bool = False,
) -> Tuple[int, Optional[int]]:
    if conflict_policy not in ("newer", "overwrite", "skip"):
        raise ValueError(f"Unsupported conflict policy: {conflict_policy}")

    if dry_run:
        if zen_profile.cookies_db_path.is_file():
            with SQLiteSnapshot(zen_profile.cookies_db_path) as snap_db:
                conn = SQLiteSnapshot.connect_readonly(snap_db)
                try:
                    cur = conn.cursor()
                    cur.execute("PRAGMA user_version")
                    row = cur.fetchone()
                    schema_ver = int(row[0]) if row and row[0] else zen_profile.schema_version
                    _simulate_or_write_batches(conn, batches, schema_ver=schema_ver, conflict_policy=conflict_policy, write=False)
                finally:
                    conn.close()
        else:
            conn = sqlite3.connect(":memory:")
            try:
                schema_ver = _ensure_moz_cookies_initialized(conn)
                _simulate_or_write_batches(conn, batches, schema_ver=schema_ver, conflict_policy=conflict_policy, write=False)
            finally:
                conn.close()
        return schema_ver, None

    conn = sqlite3.connect(str(zen_profile.cookies_db_path), timeout=15.0, isolation_level=None)
    try:
        schema_ver = _ensure_moz_cookies_initialized(conn)
        _simulate_or_write_batches(conn, batches, schema_ver=schema_ver, conflict_policy=conflict_policy, write=True)
        try:
            conn.execute("PRAGMA wal_checkpoint(TRUNCATE)")
        except sqlite3.Error:
            pass
        cur = conn.cursor()
        cur.execute("PRAGMA quick_check")
        qc = cur.fetchone()
        if not qc or str(qc[0]).lower() != "ok":
            raise MigrationError("写入后 Zen cookies.sqlite 完整性自检失败，可使用 rollback 一键恢复备份。", "verify_failed")
        cur.execute("SELECT COUNT(*) FROM moz_cookies")
        verified_total = int(cur.fetchone()[0])
    finally:
        conn.close()

    if os.name != "nt" and zen_profile.cookies_db_path.is_file():
        zen_profile.cookies_db_path.chmod(0o600)
    return schema_ver, verified_total


def _simulate_or_write_batches(
    conn: sqlite3.Connection,
    batches: Sequence[Tuple[List[ConvertedCookie], ProfileImportStats]],
    *,
    schema_ver: int,
    conflict_policy: str,
    write: bool,
) -> None:
    cur = conn.cursor()
    use_ms_expiry = schema_ver >= 16

    cur.execute("PRAGMA table_info(moz_cookies)")
    col_infos = cur.fetchall()
    col_names = [r[1] for r in col_infos]
    col_set = set(col_names)
    supports_samesite_unset = (schema_ver >= 15) and ("rawSameSite" not in col_set)

    ts_col = "updateTime" if "updateTime" in col_set else "creationTime"
    cur.execute(f"SELECT id, name, host, path, originAttributes, COALESCE({ts_col}, creationTime, 0), COALESCE(creationTime, 0) FROM moz_cookies")
    existing_map: Dict[Tuple[str, str, str, str], Tuple[int, int]] = {}
    used_creation_times: Set[int] = set()
    for row_id, name, host, path, oa, existing_ts, c_time in cur.fetchall():
        existing_map[(str(name), str(host), str(path), str(oa))] = (int(row_id), int(existing_ts or 0))
        if c_time:
            used_creation_times.add(int(c_time))

    def _allocate_unique_creation_time(preferred_us: int) -> int:
        t = preferred_us
        while t in used_creation_times:
            t += 1
        used_creation_times.add(t)
        return t

    insert_cols = [c for c in col_names if c != "id"]

    def _values_for_cookie(c: ConvertedCookie, unique_creation_us: int) -> List[Any]:
        expiry_val = c.expiry_ms if use_ms_expiry else c.expiry_sec
        ss_val = c.same_site_modern if supports_samesite_unset else c.same_site_legacy
        mapping_dict: Dict[str, Any] = {
            "originAttributes": c.origin_attributes,
            "name": c.name,
            "value": c.value,
            "host": c.host,
            "baseDomain": c.base_domain,
            "path": c.path,
            "expiry": expiry_val,
            "lastAccessed": c.last_accessed_us,
            "creationTime": unique_creation_us,
            "updateTime": c.update_time_us,
            "isSecure": c.is_secure,
            "isHttpOnly": c.is_httponly,
            "inBrowserElement": 0,
            "sameSite": ss_val,
            "rawSameSite": c.raw_same_site,
            "schemeMap": c.scheme_map,
            "isPartitionedAttributeSet": c.is_partitioned,
        }
        vals: List[Any] = []
        for col in insert_cols:
            if col in mapping_dict:
                vals.append(mapping_dict[col])
            else:
                info = next(i for i in col_infos if i[1] == col)
                vals.append(0 if "INT" in str(info[2] or "").upper() else "")
        return vals

    placeholders = ", ".join("?" for _ in insert_cols)
    quoted_insert_cols = ", ".join(f'"{c}"' for c in insert_cols)
    insert_sql = f"INSERT INTO moz_cookies ({quoted_insert_cols}) VALUES ({placeholders})"

    mutable_cols = [c for c in insert_cols if c not in ("name", "host", "path", "originAttributes", "creationTime")]
    set_clause = ", ".join(f'"{c}" = ?' for c in mutable_cols)
    update_sql = f"UPDATE moz_cookies SET {set_clause} WHERE id = ?"
    col_index = {c: idx for idx, c in enumerate(insert_cols)}

    if write:
        conn.execute("BEGIN IMMEDIATE")

    try:
        for cookies, stats in batches:
            for c in cookies:
                key = (c.name, c.host, c.path, c.origin_attributes)
                incoming_ts = c.update_time_us if "updateTime" in col_set else c.creation_time_us
                existing = existing_map.get(key)

                if existing is None:
                    uniq_c_us = _allocate_unique_creation_time(c.creation_time_us)
                    if write:
                        cur.execute(insert_sql, _values_for_cookie(c, uniq_c_us))
                        new_id = int(cur.lastrowid or 0)
                    else:
                        new_id = -1
                    existing_map[key] = (new_id, incoming_ts)
                    stats.added += 1
                    stats.domain_counts[c.base_domain] = stats.domain_counts.get(c.base_domain, 0) + 1
                else:
                    row_id, existing_ts = existing
                    should_update = conflict_policy == "overwrite" or (conflict_policy == "newer" and incoming_ts > existing_ts)
                    if not should_update:
                        stats.skipped_existing += 1
                        continue
                    if write and row_id > 0:
                        full_vals = _values_for_cookie(c, c.creation_time_us)
                        upd_vals = [full_vals[col_index[mc]] for mc in mutable_cols] + [row_id]
                        cur.execute(update_sql, upd_vals)
                    existing_map[key] = (row_id, incoming_ts)
                    stats.updated += 1
                    stats.domain_counts[c.base_domain] = stats.domain_counts.get(c.base_domain, 0) + 1

        if write:
            conn.execute("COMMIT")
    except Exception:
        if write:
            conn.execute("ROLLBACK")
        raise


# ---------------------------------------------------------------------------
# High-Level Orchestrator (Used by both CLI and Local Web GUI)
# ---------------------------------------------------------------------------

def parse_container_map_arg(raw_arg: Optional[str]) -> Dict[str, int]:
    if not raw_arg:
        return {}
    result: Dict[str, int] = {}
    for pair in raw_arg.split(","):
        pair = pair.strip()
        if not pair:
            continue
        if "=" not in pair:
            raise MigrationError(f"无效的 --container-map 项 '{pair}'，格式应为 'Profile 1=2,Work=3'。", "bad_args")
        k, v = pair.split("=", 1)
        try:
            cid = int(v.strip())
            if cid < 0:
                raise ValueError()
        except ValueError as exc:
            raise MigrationError(f"--container-map 中的 userContextId 必须为非负整数: '{v}'", "bad_args") from exc
        result[k.strip()] = cid
    return result


def select_zen_profile(zen_profiles: Sequence[ZenProfileInfo], selector: Optional[str] = None) -> ZenProfileInfo:
    if not selector:
        return next((p for p in zen_profiles if p.is_default), zen_profiles[0])
    needle = selector.strip().lower()
    for p in zen_profiles:
        if needle in (p.name.lower(), p.path.name.lower(), str(p.path).lower()):
            return p
    for p in zen_profiles:
        if needle in p.name.lower() or needle in p.path.name.lower():
            return p
    avail = ", ".join(f"{p.name} ({p.path.name})" for p in zen_profiles)
    raise MigrationError(f"未找到匹配的 Zen Profile '{selector}'。可用列表: {avail}", "zen_profile_not_found")


def run_cookie_migration(
    *,
    arc_path: Optional[str] = None,
    zen_path: Optional[str] = None,
    zen_profile_selector: Optional[str] = None,
    arc_profile_filters: Sequence[str] = (),
    domain_filters: Sequence[str] = (),
    exclude_domain_filters: Sequence[str] = (),
    selected_base_domains: Optional[Sequence[str]] = None,
    only_auth_sites: bool = False,
    skip_tracker_domains: bool = False,
    container_map: Optional[Dict[str, int]] = None,
    single_container: Optional[int] = None,
    auto_create_containers: bool = True,
    conflict_policy: str = "newer",
    include_session: bool = False,
    session_ttl_hours: float = 24.0,
    partitioned_mode: str = "convert",
    dry_run: bool = False,
    quit_zen: bool = False,
    explicit_passphrase: Optional[str] = None,
) -> ImportRunReport:
    arc_root = resolve_arc_root(arc_path)
    arc_profiles = discover_arc_profiles(arc_root)
    if arc_profile_filters:
        lowered = {f.strip().lower() for f in arc_profile_filters if f.strip()}
        arc_profiles = [p for p in arc_profiles if p.dir_name.lower() in lowered or p.display_name.lower() in lowered]
        if not arc_profiles:
            raise MigrationError("指定的 --arc-profile 未匹配到任何 Arc Profile。", "arc_profile_not_found")

    zen_profiles = discover_zen_profiles(zen_path)
    zen_prof = select_zen_profile(zen_profiles, zen_profile_selector)

    allowed_bds: Optional[Set[str]] = None
    if selected_base_domains is not None:
        allowed_bds = {strip_brackets_and_dots(d) for d in selected_base_domains if strip_brackets_and_dots(d)}
        if not allowed_bds:
            raise MigrationError("未勾选任何要导入的站点（请至少勾选 1 个站点）。", "empty_site_selection")

    if only_auth_sites or skip_tracker_domains:
        catalog = scan_site_catalog(arc_profiles, zen_prof)
        qualifying = {
            s.base_domain
            for s in catalog
            if (not only_auth_sites or s.has_auth_signal)
            and (not skip_tracker_domains or not s.is_tracker_domain)
        }
        allowed_bds = qualifying if allowed_bds is None else (allowed_bds & qualifying)

    mappings = build_profile_mappings(
        arc_profiles,
        zen_prof,
        explicit_map=container_map,
        single_container=single_container,
        auto_create_containers=auto_create_containers,
    )
    mapping_by_dir = {m.arc_dir_name: m for m in mappings}

    if not dry_run and is_zen_running(zen_prof.path):
        if quit_zen:
            quit_zen_gracefully(zen_prof.path)
        else:
            raise MigrationError(
                "检测到 Zen 浏览器正在运行！Zen 退出时会覆盖内存中的 Cookie 库。请先退出 Zen，或添加 `--quit-zen` 参数自动优雅退出后再导入。",
                "zen_running",
            )

    user_data_dir = arc_root / "User Data" if (arc_root / "User Data").is_dir() else arc_root
    now_us = int(time.time() * 1_000_000)

    batches: List[Tuple[List[ConvertedCookie], ProfileImportStats]] = []
    with EphemeralArcKeyVault(user_data_dir, explicit_passphrase=explicit_passphrase) as vault:
        for arc_prof in arc_profiles:
            m = mapping_by_dir[arc_prof.dir_name]
            cookies, st = read_and_convert_arc_profile_cookies(
                arc_prof,
                m,
                vault,
                now_us=now_us,
                domain_filters=domain_filters,
                exclude_domain_filters=exclude_domain_filters,
                allowed_base_domains=allowed_bds,
                include_session=include_session,
                session_ttl_hours=session_ttl_hours,
                partitioned_mode=partitioned_mode,
            )
            batches.append((cookies, st))

    backup_dir: Optional[Path] = None
    created_containers: List[ZenContainerInfo] = []
    if not dry_run:
        backup_dir = create_zen_backup(zen_prof)
        created_containers = ensure_zen_containers_written(zen_prof.containers_path, mappings)

    schema_ver, verified_total = apply_cookies_to_zen(zen_prof, batches, conflict_policy=conflict_policy, dry_run=dry_run)

    return ImportRunReport(
        dry_run=dry_run,
        arc_root=str(arc_root),
        zen_profile=str(zen_prof.path),
        zen_schema_version=schema_ver,
        expiry_unit="milliseconds (Gecko Schema 16+)" if schema_ver >= 16 else "seconds (Legacy Schema <=15)",
        backup_dir=str(backup_dir) if backup_dir else None,
        created_containers=created_containers,
        profile_stats=[st for _, st in batches],
        verified_target_total=verified_total,
    )


# ---------------------------------------------------------------------------
# Terminal Formatting
# ---------------------------------------------------------------------------

def print_scan_overview(
    arc_root: Path,
    arc_profiles: Sequence[ArcProfileInfo],
    zen_profiles: Sequence[ZenProfileInfo],
    selected_zen: ZenProfileInfo,
    mappings: Sequence[ProfileMapping],
) -> None:
    print("=" * 76)
    print("  Arc -> Zen Cookie 无缝迁移工具 (参照 Ardia Browser Rust 架构实现)")
    print("=" * 76)
    print(f"\n[1] Arc 数据源目录: {arc_root}")
    for p in arc_profiles:
        spaces_str = f" | Spaces: {', '.join(p.space_names)}" if p.space_names else ""
        email_str = f" <{p.account_email}>" if p.account_email else ""
        print(f"    - {p.dir_name} ({p.display_name}{email_str}): 共 {p.total_rows} 条记录 (其中加密 {p.encrypted_rows} 条){spaces_str}")

    print(f"\n[2] Zen 目标配置 ({len(zen_profiles)} 个已发现，当前选中 `*`):")
    for zp in zen_profiles:
        mark = "*" if zp.path == selected_zen.path else " "
        unit = "毫秒 ms (Firefox 142+)" if zp.schema_version >= 16 else "秒 s (旧版)"
        running_tag = " [正在运行!]" if is_zen_running(zp.path) else ""
        print(f"   {mark} {zp.name} -> {zp.path}{running_tag}")
        print(f"       Schema v{zp.schema_version} (expiry={unit}) | 公开容器: {len(zp.containers)} 个 | Zen Spaces: {len(zp.workspaces)} 个")

    print("\n[3] Arc Profile -> Zen 容器 (userContextId) 自动对齐映射:")
    for m in mappings:
        cid_tag = "userContextId=0 (无前缀)" if m.user_context_id == 0 else f"^userContextId={m.user_context_id}"
        new_tag = " [导入时自动创建容器]" if m.needs_container_creation else ""
        print(f"    - Arc [{m.arc_dir_name} / {m.arc_display_name}]  ==>  Zen 容器 [{m.container_name}] ({cid_tag}){new_tag}")
        print(f"        依据: {m.match_reason}")
    print()


def print_sites_table(catalog: Sequence[SiteCatalogEntry], limit: int = 60) -> None:
    auth_cnt = sum(1 for s in catalog if s.has_auth_signal)
    missing_cnt = sum(1 for s in catalog if s.zen_existing_count == 0 and not s.is_tracker_domain)
    tracker_cnt = sum(1 for s in catalog if s.is_tracker_domain)
    print("=" * 88)
    print(
        f"  Arc 站点目录预览 (共 {len(catalog)} 个有效主域名 | "
        f"疑似登录态: {auth_cnt} 个 | Zen 尚未拥有: {missing_cnt} 个 | 纯追踪域名: {tracker_cnt} 个)"
    )
    print("=" * 88)
    print(f"  {'站点主域名':<28} {'持久/会话':<12} {'状态标签':<22} {'关键登录态 Cookie 名称'}")
    print("-" * 88)
    shown = catalog[:limit] if limit > 0 else catalog
    for s in shown:
        cnt_str = f"{s.persistent_count} / {s.session_count}"
        tags = []
        if s.has_auth_signal:
            tags.append("[登录态]")
        elif s.is_tracker_domain:
            tags.append("[追踪器]")
        if s.zen_existing_count == 0:
            tags.append("Zen缺失")
        elif s.arc_has_newer:
            tags.append(f"Arc较新(Zen:{s.zen_existing_count})")
        else:
            tags.append(f"Zen已有({s.zen_existing_count})")
        tag_str = " ".join(tags)
        sample_names = ", ".join((s.auth_cookie_names or s.cookie_names)[:4])
        if len(sample_names) > 26:
            sample_names = sample_names[:23] + "..."
        print(f"  {s.base_domain:<28} {cnt_str:<12} {tag_str:<22} {sample_names}")
    if limit > 0 and len(catalog) > limit:
        print(f"  ... 其余 {len(catalog) - limit} 个站点已省略（加 --limit 0 查看全部，或运行 --gui 打开可视化筛选面板）")
    print("=" * 88 + "\n")


def print_import_report(report: ImportRunReport) -> None:
    mode_banner = "【DRY-RUN 预演报告（未修改任何 Zen 文件）】" if report.dry_run else "【正式导入完成报告】"
    print("\n" + "=" * 76)
    print(f"  {mode_banner}")
    print("=" * 76)
    print(f"  Zen Profile       : {report.zen_profile}")
    print(f"  cookies.sqlite 版本: Schema v{report.zen_schema_version} | expiry 单位: {report.expiry_unit}")
    if report.backup_dir:
        print(f"  自动备份目录      : {report.backup_dir}")
    if report.created_containers:
        c_list = ", ".join(f"{c.name} (#{c.user_context_id})" for c in report.created_containers)
        print(f"  新建 Zen 容器     : {c_list}")

    print("-" * 76)
    for st in report.profile_stats:
        cid_str = "Default(0)" if st.user_context_id == 0 else f"#{st.user_context_id}"
        print(f"  * Arc [{st.arc_profile} / {st.arc_display_name}] -> Zen 容器 [{st.container_name} {cid_str}]")
        print(f"      读取总数: {st.read_total} | 新增写入: {st.added} | 更新旧值: {st.updated} | 保留较新/已存在: {st.skipped_existing}")
        skipped_parts = []
        if st.skipped_expired:
            skipped_parts.append(f"已过期={st.skipped_expired}")
        if st.skipped_session:
            skipped_parts.append(f"临时会话Cookie={st.skipped_session} (加 --include-session 可一并迁移)")
        if st.skipped_partitioned:
            skipped_parts.append(f"分区跳过={st.skipped_partitioned}")
        if st.skipped_domain_filter:
            skipped_parts.append(f"站点未选中/过滤={st.skipped_domain_filter}")
        if st.skipped_invalid:
            skipped_parts.append(f"格式不合规={st.skipped_invalid}")
        if st.decrypt_failed:
            skipped_parts.append(f"解密失败={st.decrypt_failed}")
        if st.v20_unsupported:
            skipped_parts.append(f"Windows-v20保护={st.v20_unsupported}")
        if skipped_parts:
            print("      跳过明细: " + ", ".join(skipped_parts))

        if st.domain_counts:
            top_domains = sorted(st.domain_counts.items(), key=lambda kv: (-kv[1], kv[0]))[:10]
            top_str = ", ".join(f"{d} ({cnt})" for d, cnt in top_domains)
            print(f"      命中站点: {top_str}")

    totals = report.summary_totals()
    print("-" * 76)
    print(
        f"  合计 => 新增: {totals['added']} | 更新: {totals['updated']} | "
        f"跳过已存在: {totals['skipped_existing']} | 站点过滤: {totals['skipped_domain_filter']} | "
        f"过期/会话跳过: {totals['skipped_expired'] + totals['skipped_session']} | "
        f"解密失败: {totals['decrypt_failed'] + totals['v20_unsupported']}"
    )
    if report.verified_target_total is not None:
        print(f"  目标库校验 => Zen cookies.sqlite 完整性 OK，当前库内有效 Cookie 总数: {report.verified_target_total}")
        print("  回滚指令   => 如需恢复导入前状态，运行: python3 arc2zen_cookies.py rollback")
    print("=" * 76 + "\n")


# ---------------------------------------------------------------------------
# Local Loopback Web GUI (--gui) with Full Interactive Visual Site Picker
# ---------------------------------------------------------------------------

GUI_TEMPLATE = """<!doctype html>
<html lang="zh-CN">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Arc → Zen 站点 Cookie 可视化迁移助手</title>
<style>
  :root {
    --bg: #f4f6fa; --surface: #ffffff; --surface-alt: #f8fafd; --border: #e3e8f0;
    --text: #141824; --muted: #5a6478; --accent: #2956e8; --accent-hover: #1d44c7;
    --accent-soft: #eef2ff; --ok-bg: #ecfdf3; --ok-fg: #067647; --ok-bd: #abefc6;
    --warn-bg: #fffaeb; --warn-fg: #93370d; --warn-bd: #fedf89;
    --err-bg: #fef3f2; --err-fg: #b42318; --err-bd: #fecdca;
  }
  * { box-sizing: border-box; }
  body {
    margin: 0; padding: 28px 18px 110px; background: var(--bg); color: var(--text);
    font: 13.5px/1.55 -apple-system, BlinkMacSystemFont, "SF Pro Text", "PingFang SC", sans-serif;
  }
  .wrap { max-width: 1040px; margin: 0 auto; }
  header { display: flex; justify-content: space-between; align-items: flex-start; gap: 16px; margin-bottom: 18px; }
  h1 { margin: 0 0 5px; font-size: 21px; font-weight: 720; letter-spacing: -0.015em; }
  .sub { color: var(--muted); margin: 0; font-size: 13px; }
  .badge-top {
    padding: 5px 11px; border-radius: 999px; font-size: 12px; font-weight: 600;
    background: var(--accent-soft); color: var(--accent); white-space: nowrap;
  }
  .card {
    background: var(--surface); border: 1px solid var(--border); border-radius: 14px;
    padding: 18px 20px; margin-bottom: 14px; box-shadow: 0 1px 2px rgba(16,24,40,0.03);
  }
  .card-head { display: flex; justify-content: space-between; align-items: center; gap: 12px; margin-bottom: 12px; flex-wrap: wrap; }
  .card h2 { margin: 0; font-size: 15px; font-weight: 680; }
  .grid { display: grid; grid-template-columns: repeat(auto-fit, minmax(240px, 1fr)); gap: 12px; }
  label.fld { display: block; font-size: 12px; font-weight: 600; color: var(--muted); margin-bottom: 4px; }
  select, input[type="text"] {
    width: 100%; padding: 8px 11px; border: 1px solid var(--border); border-radius: 9px;
    font-size: 13.5px; color: var(--text); background: #fff; outline: none;
  }
  select:focus, input[type="text"]:focus { border-color: var(--accent); box-shadow: 0 0 0 3px rgba(41,86,232,0.12); }
  .checks { display: flex; flex-wrap: wrap; gap: 16px; margin-top: 12px; }
  .checks label { display: inline-flex; align-items: center; gap: 6px; color: var(--text); font-weight: 500; cursor: pointer; user-select: none; }
  table { width: 100%; border-collapse: collapse; font-size: 13px; }
  th, td { text-align: left; padding: 9px 10px; border-bottom: 1px solid var(--border); vertical-align: top; }
  th { color: var(--muted); font-weight: 600; font-size: 12px; background: var(--surface-alt); position: sticky; top: 0; z-index: 2; }
  tr:last-child td { border-bottom: none; }

  /* Visual Site Picker Styles */
  .toolbar { display: grid; grid-template-columns: 1fr 220px; gap: 10px; margin-bottom: 11px; }
  @media (max-width: 680px) { .toolbar { grid-template-columns: 1fr; } }
  .search-wrap { position: relative; }
  .search-clear {
    position: absolute; right: 9px; top: 50%; transform: translateY(-50%);
    border: none; background: transparent; color: var(--muted); cursor: pointer; padding: 2px 6px; font-size: 14px;
  }
  .filter-bar { display: flex; justify-content: space-between; align-items: center; gap: 10px; flex-wrap: wrap; margin-bottom: 10px; }
  .tabs { display: flex; gap: 6px; flex-wrap: wrap; }
  .tab {
    padding: 5px 11px; border-radius: 999px; border: 1px solid var(--border); background: #fff;
    color: var(--muted); font-size: 12.5px; font-weight: 600; cursor: pointer; transition: all .12s;
  }
  .tab.active { background: var(--accent); border-color: var(--accent); color: #fff; }
  .quick-btns { display: flex; gap: 7px; flex-wrap: wrap; margin-bottom: 10px; padding-bottom: 10px; border-bottom: 1px dashed var(--border); }
  button {
    padding: 7px 13px; border-radius: 8px; border: 1px solid var(--border);
    background: #fff; color: var(--text); font-weight: 600; font-size: 12.8px; cursor: pointer;
  }
  button:hover:not(:disabled) { background: #f5f7fb; }
  button.sm { padding: 5px 10px; font-size: 12px; border-radius: 7px; }
  button.primary { background: var(--accent); border-color: var(--accent); color: #fff; }
  button.primary:hover:not(:disabled) { background: var(--accent-hover); }
  button.soft { background: var(--accent-soft); border-color: #d6e0ff; color: var(--accent); }
  button:disabled { opacity: 0.52; cursor: not-allowed; }

  .site-list-box {
    max-height: 470px; overflow-y: auto; border: 1px solid var(--border); border-radius: 11px; background: #fff;
  }
  tr.site-row { cursor: pointer; transition: background .08s; }
  tr.site-row:hover { background: #f8faff; }
  tr.site-row.checked { background: #f3f6ff; }
  .dom-cell { display: flex; align-items: flex-start; gap: 9px; }
  .avatar {
    width: 24px; height: 24px; border-radius: 6px; background: #eaeff8; color: #2c3e66;
    font-weight: 700; font-size: 12px; display: inline-flex; align-items: center; justify-content: center; flex-shrink: 0; margin-top: 1px;
  }
  .avatar.auth { background: #e0ebff; color: #1d44c7; }
  .dom-title { font-weight: 650; font-size: 13.5px; color: var(--text); }
  .dom-meta { font-size: 11.8px; color: var(--muted); margin-top: 2px; }
  details.sub-details { margin-top: 4px; font-size: 11.8px; color: var(--muted); }
  details.sub-details summary { cursor: pointer; color: var(--accent); font-weight: 500; outline: none; display: inline-block; }
  .tag { display: inline-block; padding: 2px 7px; border-radius: 999px; font-size: 11.5px; font-weight: 600; margin: 1px 4px 1px 0; white-space: nowrap; }
  .tag.auth { background: #ecfdf3; color: #067647; border: 1px solid #abefc6; }
  .tag.new { background: #eef2ff; color: #2956e8; border: 1px solid #d6e0ff; }
  .tag.newer { background: #fffaeb; color: #b54708; border: 1px solid #fedf89; }
  .tag.exist { background: #f2f4f7; color: #475467; }
  .tag.tracker { background: #fef3f2; color: #b42318; }
  .pill { display: inline-block; padding: 1px 7px; border-radius: 6px; font-size: 11.5px; background: #f2f4f7; color: #344054; margin: 2px 4px 2px 0; font-family: ui-monospace, SFMono-Regular, Menlo, monospace; }
  .pill.auth-cookie { background: #e6f4ea; color: #0d652d; font-weight: 600; }
  code { font-family: ui-monospace, SFMono-Regular, Menlo, monospace; font-size: 12px; background: #f2f4f7; padding: 2px 5px; border-radius: 5px; }

  .banner { padding: 11px 14px; border-radius: 10px; margin-bottom: 14px; font-size: 13px; display: none; }
  .banner.ok { display: block; background: var(--ok-bg); color: var(--ok-fg); border: 1px solid var(--ok-bd); }
  .banner.warn { display: block; background: var(--warn-bg); color: var(--warn-fg); border: 1px solid var(--warn-bd); }
  .banner.err { display: block; background: var(--err-bg); color: var(--err-fg); border: 1px solid var(--err-bd); }

  .sticky-bar {
    position: fixed; left: 0; right: 0; bottom: 0; z-index: 20;
    background: rgba(255,255,255,0.94); backdrop-filter: blur(10px);
    border-top: 1px solid var(--border); padding: 12px 20px;
    box-shadow: 0 -4px 16px rgba(16,24,40,0.06);
  }
  .sticky-inner {
    max-width: 1040px; margin: 0 auto; display: flex; justify-content: space-between; align-items: center; gap: 14px; flex-wrap: wrap;
  }
  .sel-stats { font-size: 13.5px; color: var(--text); }
  .sel-stats strong { color: var(--accent); font-size: 15px; }
  .sticky-actions { display: flex; gap: 9px; flex-wrap: wrap; }
</style>
</head>
<body>
<div class="wrap">
  <header>
    <div>
      <h1>Arc → Zen 站点 Cookie 可视化迁移面板</h1>
      <p class="sub">免钥匙串实时扫描全部站点 · 智能识别登录态 Cookie · 与 Zen 现有库对比 · 支持按站点精确勾选导入（Shift+点击可连选）</p>
    </div>
    <div style="display:flex;gap:8px;align-items:center;">
      <span class="badge-top">v1.2 · Local 127.0.0.1</span>
      <button class="sm" onclick="refreshAll()">重新扫描</button>
    </div>
  </header>

  <div id="alertBox" class="banner"></div>

  <div class="card">
    <div class="card-head"><h2>1. 目标 Zen Profile 与全局导入策略</h2></div>
    <div class="grid">
      <div>
        <label class="fld" for="zenProfile">目标 Zen Profile</label>
        <select id="zenProfile"></select>
      </div>
      <div>
        <label class="fld" for="conflictPolicy">同键 Cookie 冲突策略</label>
        <select id="conflictPolicy">
          <option value="newer" selected>仅当 Arc 时间戳较新时更新 (推荐)</option>
          <option value="skip">保留 Zen 已有 Cookie (不覆盖)</option>
          <option value="overwrite">始终以 Arc Cookie 覆盖</option>
        </select>
      </div>
    </div>
    <div class="checks">
      <label><input type="checkbox" id="includeSession" checked onchange="updateSummaryBar();renderSitesTable();"> 同时迁移会话级 Cookie（赋予 24h 有效期以防活跃登录态丢失）</label>
      <label><input type="checkbox" id="convertPartitioned" checked> 转换 CHIPS 分区 Cookie (<code>partitionKey</code>)</label>
      <label><input type="checkbox" id="autoQuitZen" checked> 导入前自动优雅退出运行中的 Zen 浏览器</label>
    </div>
  </div>

  <div class="card">
    <div class="card-head"><h2>2. Arc Profile → Zen 容器 (userContextId) 映射</h2></div>
    <table>
      <thead>
        <tr><th style="width:48px">启用</th><th>Arc Profile / 关联 Spaces</th><th>Cookie 总记录</th><th>目标 Zen 容器</th><th>匹配依据</th></tr>
      </thead>
      <tbody id="mappingBody"><tr><td colspan="5">正在读取本地浏览器配置…</td></tr></tbody>
    </table>
  </div>

  <div class="card">
    <div class="card-head">
      <h2>3. 可视化站点筛选（按需勾选要导入的站点）</h2>
      <label style="display:inline-flex;align-items:center;gap:6px;font-size:12.5px;color:var(--muted);cursor:pointer;user-select:none;">
        <input type="checkbox" id="hideTrackers" checked onchange="renderSitesTable()">
        自动隐藏纯广告/统计追踪域名 (<span id="trackerCountLabel">0</span> 个)
      </label>
    </div>

    <div class="toolbar">
      <div class="search-wrap">
        <input id="siteSearch" type="text" placeholder="🔍 搜索站点域名、子域名或 Cookie 名称（例如 github、linux.do、google、SESSDATA、user_session）…" oninput="renderSitesTable()">
        <button class="search-clear" title="清空搜索" onclick="document.getElementById('siteSearch').value='';renderSitesTable();">✕</button>
      </div>
      <div>
        <select id="siteSort" onchange="renderSitesTable()">
          <option value="recommended" selected>排序：登录态优先 + 数量</option>
          <option value="recent">排序：最近访问/活跃时间</option>
          <option value="count">排序：Cookie 数量最多</option>
          <option value="alpha">排序：域名 A → Z</option>
        </select>
      </div>
    </div>

    <div class="filter-bar">
      <div class="tabs" id="filterTabs">
        <button class="tab active" data-tab="all" onclick="setFilterTab('all')">全部站点 (0)</button>
        <button class="tab" data-tab="auth" onclick="setFilterTab('auth')">🔑 疑似含登录态 (0)</button>
        <button class="tab" data-tab="missing" onclick="setFilterTab('missing')">🆕 Zen 尚未拥有 (0)</button>
        <button class="tab" data-tab="newer" onclick="setFilterTab('newer')">🔄 Arc 较新 (0)</button>
        <button class="tab" data-tab="selected" onclick="setFilterTab('selected')">✓ 已勾选 (0)</button>
      </div>
    </div>

    <div class="quick-btns">
      <button class="sm soft" onclick="selectPreset('auth')">⚡ 一键仅选疑似登录态站点</button>
      <button class="sm soft" onclick="selectPreset('missing')">🆕 仅选 Zen 缺失站点</button>
      <button class="sm" onclick="selectVisible(true)">全选当前列表</button>
      <button class="sm" onclick="invertVisible()">反选当前列表</button>
      <button class="sm" onclick="selectPreset('none')">清空全部已选</button>
    </div>

    <div class="site-list-box">
      <table>
        <thead>
          <tr>
            <th style="width:42px;text-align:center;"><input type="checkbox" id="masterVisibleCheck" title="全选/取消当前可见列表" onchange="selectVisible(this.checked)"></th>
            <th>站点主域名 (展开可看子域与 Cookie 名)</th>
            <th style="width:240px;">登录态与 Zen 对比状态</th>
            <th style="width:155px;">有效 Cookie 明细</th>
            <th style="width:110px;">最近活跃</th>
          </tr>
        </thead>
        <tbody id="sitesBody"><tr><td colspan="5" style="padding:24px;text-align:center;color:var(--muted);">正在扫描 Arc 站点列表…</td></tr></tbody>
      </table>
    </div>
  </div>

  <div class="card" id="resultCard" style="display:none;">
    <div class="card-head"><h2 id="resultTitle">执行结果</h2></div>
    <div id="resultSummary"></div>
  </div>
</div>

<div class="sticky-bar">
  <div class="sticky-inner">
    <div class="sel-stats" id="selectionSummary">已勾选 <strong>0</strong> 个站点</div>
    <div class="sticky-actions">
      <button onclick="runRollback()">回滚最近备份</button>
      <button id="btnDryRun" onclick="runAction(true)">预演所选站点 (Dry-Run)</button>
      <button id="btnImport" class="primary" onclick="runAction(false)">一键备份并导入所选站点</button>
    </div>
  </div>
</div>

<script>
const TOKEN = __CSRF_TOKEN__;
let allSites = [];
let selectedDomains = new Set();
let activeTab = 'all';
let visibleList = [];
let lastClickedIdx = -1;
let initializedSelection = false;

function setAlert(kind, msg) {
  const box = document.getElementById('alertBox');
  if (!msg) { box.className = 'banner'; box.textContent = ''; return; }
  box.className = 'banner ' + kind;
  box.textContent = msg;
}

function escapeHtml(s) {
  return String(s).replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
}

function formatRelativeTime(ms) {
  if (!ms || ms <= 0) return '-';
  const diffSec = Math.max(0, Math.floor((Date.now() - ms) / 1000));
  if (diffSec < 120) return '刚刚';
  if (diffSec < 3600) return Math.floor(diffSec / 60) + ' 分钟前';
  if (diffSec < 86400) return Math.floor(diffSec / 3600) + ' 小时前';
  if (diffSec < 86400 * 30) return Math.floor(diffSec / 86400) + ' 天前';
  const d = new Date(ms);
  return d.getFullYear() + '-' + String(d.getMonth() + 1).padStart(2, '0') + '-' + String(d.getDate()).padStart(2, '0');
}

async function api(path, body) {
  const res = await fetch(path, {
    method: 'POST',
    headers: { 'Content-Type': 'application/json', 'X-Arc2Zen-Token': TOKEN },
    body: JSON.stringify(body || {})
  });
  const data = await res.json();
  if (!res.ok || data.error) throw new Error(data.error || ('HTTP ' + res.status));
  return data;
}

function getCheckedArcProfiles() {
  return [...document.querySelectorAll('.profCheck:checked')].map(el => el.value);
}

async function refreshAll(selectedZen) {
  setAlert('', '');
  try {
    const scanData = await api('/api/scan', { zen_profile: selectedZen || null });
    const sel = document.getElementById('zenProfile');
    sel.innerHTML = '';
    for (const zp of scanData.zen_profiles) {
      const opt = document.createElement('option');
      opt.value = zp.path;
      opt.textContent = `${zp.name} (Schema v${zp.schema_version}${zp.running ? ' · 运行中' : ''})`;
      if (zp.path === scanData.selected_zen_path) opt.selected = true;
      sel.appendChild(opt);
    }
    sel.onchange = () => refreshAll(sel.value);

    const tbody = document.getElementById('mappingBody');
    tbody.innerHTML = '';
    for (const row of scanData.rows) {
      const tr = document.createElement('tr');
      const spaces = (row.spaces || []).map(s => `<span class="tag exist">${escapeHtml(s)}</span>`).join('') || '<span style="color:#888">无关联 Space</span>';
      const cidText = row.user_context_id === 0 ? 'Default (0)' : `#${row.user_context_id}`;
      tr.innerHTML = `
        <td><input type="checkbox" class="profCheck" value="${escapeHtml(row.dir_name)}" checked onchange="loadSitesCatalog()"></td>
        <td><strong>${escapeHtml(row.display_name)}</strong> <code>${escapeHtml(row.dir_name)}</code><br>${spaces}</td>
        <td>${row.total_rows} 条 <span style="color:#667085">(加密 ${row.encrypted_rows})</span></td>
        <td><strong>${escapeHtml(row.container_name)}</strong> <code>${cidText}</code>${row.needs_creation ? '<br><span class="tag new">自动新建</span>' : ''}</td>
        <td>${escapeHtml(row.match_reason)}</td>
      `;
      tbody.appendChild(tr);
    }
    if (scanData.zen_running) {
      setAlert('warn', '检测到 Zen 正在运行。已默认勾选“导入前自动优雅退出运行中的 Zen 浏览器”，点击正式导入时将安全关闭 Zen 后再写入。');
    }
    await loadSitesCatalog();
  } catch (e) {
    setAlert('err', e.message);
  }
}

async function loadSitesCatalog() {
  const checkedProfs = getCheckedArcProfiles();
  if (!checkedProfs.length) {
    allSites = [];
    renderSitesTable();
    return;
  }
  const zenProf = document.getElementById('zenProfile').value;
  const res = await api('/api/sites', { zen_profile: zenProf, arc_profiles: checkedProfs });
  allSites = res.sites || [];
  const trackerTotal = allSites.filter(s => s.is_tracker_domain).length;
  document.getElementById('trackerCountLabel').textContent = String(trackerTotal);

  if (!initializedSelection) {
    // Default: pre-select all non-tracker sites so ad junk is excluded out of the box
    selectedDomains = new Set(allSites.filter(s => !s.is_tracker_domain).map(s => s.base_domain));
    initializedSelection = true;
  } else {
    const validSet = new Set(allSites.map(s => s.base_domain));
    selectedDomains = new Set([...selectedDomains].filter(d => validSet.has(d)));
  }
  renderSitesTable();
}

function setFilterTab(tab) {
  activeTab = tab;
  for (const btn of document.querySelectorAll('#filterTabs .tab')) {
    btn.classList.toggle('active', btn.dataset.tab === tab);
  }
  renderSitesTable();
}

function renderSitesTable() {
  const hideTrackers = document.getElementById('hideTrackers').checked;
  const includeSess = document.getElementById('includeSession').checked;
  const q = document.getElementById('siteSearch').value.trim().toLowerCase();
  const sortMode = document.getElementById('siteSort').value;

  const basePool = allSites.filter(s => {
    if (hideTrackers && s.is_tracker_domain) return false;
    const usableCount = s.persistent_count + (includeSess ? s.session_count : 0);
    if (usableCount <= 0) return false;
    return true;
  });

  // Update tab counters
  const counts = {
    all: basePool.length,
    auth: basePool.filter(s => s.has_auth_signal).length,
    missing: basePool.filter(s => s.zen_existing_count === 0).length,
    newer: basePool.filter(s => s.zen_existing_count > 0 && s.arc_has_newer).length,
    selected: basePool.filter(s => selectedDomains.has(s.base_domain)).length
  };
  const labels = {
    all: `全部站点 (${counts.all})`,
    auth: `🔑 疑似含登录态 (${counts.auth})`,
    missing: `🆕 Zen 尚未拥有 (${counts.missing})`,
    newer: `🔄 Arc 较新 (${counts.newer})`,
    selected: `✓ 已勾选 (${counts.selected})`
  };
  for (const btn of document.querySelectorAll('#filterTabs .tab')) {
    const k = btn.dataset.tab;
    if (labels[k]) btn.textContent = labels[k];
  }

  let filtered = basePool.filter(s => {
    if (activeTab === 'auth' && !s.has_auth_signal) return false;
    if (activeTab === 'missing' && s.zen_existing_count > 0) return false;
    if (activeTab === 'newer' && !(s.zen_existing_count > 0 && s.arc_has_newer)) return false;
    if (activeTab === 'selected' && !selectedDomains.has(s.base_domain)) return false;
    if (q) {
      const inDomain = s.base_domain.toLowerCase().includes(q);
      const inHosts = (s.hosts || []).some(h => h.toLowerCase().includes(q));
      const inNames = (s.cookie_names || []).some(n => n.toLowerCase().includes(q));
      if (!inDomain && !inHosts && !inNames) return false;
    }
    return true;
  });

  filtered.sort((a, b) => {
    const cntA = a.persistent_count + (includeSess ? a.session_count : 0);
    const cntB = b.persistent_count + (includeSess ? b.session_count : 0);
    if (sortMode === 'recent') return (b.last_active_ms - a.last_active_ms) || a.base_domain.localeCompare(b.base_domain);
    if (sortMode === 'count') return (cntB - cntA) || a.base_domain.localeCompare(b.base_domain);
    if (sortMode === 'alpha') return a.base_domain.localeCompare(b.base_domain);
    // recommended
    if (a.has_auth_signal !== b.has_auth_signal) return a.has_auth_signal ? -1 : 1;
    if (a.is_tracker_domain !== b.is_tracker_domain) return a.is_tracker_domain ? 1 : -1;
    return (cntB - cntA) || a.base_domain.localeCompare(b.base_domain);
  });

  visibleList = filtered;
  lastClickedIdx = -1;

  const tbody = document.getElementById('sitesBody');
  if (!filtered.length) {
    tbody.innerHTML = '<tr><td colspan="5" style="padding:28px;text-align:center;color:var(--muted);">没有符合当前筛选条件的站点。</td></tr>';
    document.getElementById('masterVisibleCheck').checked = false;
    updateSummaryBar();
    return;
  }

  const allVisChecked = filtered.every(s => selectedDomains.has(s.base_domain));
  document.getElementById('masterVisibleCheck').checked = allVisChecked;

  const rowsHtml = filtered.map((s, idx) => {
    const isChecked = selectedDomains.has(s.base_domain);
    const letter = (s.base_domain.replace(/^[^a-z0-9]/i, '')[0] || '?').toUpperCase();
    const authSet = new Set(s.auth_cookie_names || []);
    const cookiePills = (s.cookie_names || []).map(n =>
      `<span class="pill${authSet.has(n) ? ' auth-cookie' : ''}">${escapeHtml(n)}</span>`
    ).join('');
    const hostPills = (s.hosts || []).map(h => `<code>${escapeHtml(h)}</code>`).join(' ');

    let badges = '';
    if (s.has_auth_signal) {
      const previewAuth = (s.auth_cookie_names || []).slice(0, 2).join(', ');
      badges += `<span class="tag auth" title="${escapeHtml((s.auth_cookie_names||[]).join(', '))}">🔑 登录态 (${escapeHtml(previewAuth)})</span>`;
    } else if (s.is_tracker_domain) {
      badges += `<span class="tag tracker">🚫 广告/统计追踪</span>`;
    }
    if (s.zen_existing_count === 0) {
      badges += `<span class="tag new">🆕 Zen 无记录</span>`;
    } else if (s.arc_has_newer) {
      badges += `<span class="tag newer">🔄 Arc 较新 (Zen:${s.zen_existing_count})</span>`;
    } else {
      badges += `<span class="tag exist">✓ Zen 已有 ${s.zen_existing_count} 条</span>`;
    }

    let cntHtml = `<strong>${s.persistent_count}</strong> 持久`;
    if (s.session_count > 0) {
      cntHtml += includeSess
        ? ` + <strong>${s.session_count}</strong> 会话`
        : ` <span style="color:#98a2b3">(+${s.session_count} 会话跳过)</span>`;
    }
    if (s.partitioned_count > 0) {
      cntHtml += `<div style="font-size:11.5px;color:var(--muted);">含 CHIPS 分区 ${s.partitioned_count} 条</div>`;
    }

    return `
      <tr class="site-row${isChecked ? ' checked' : ''}" onclick="onRowClick(event, ${idx})">
        <td style="text-align:center;"><input type="checkbox" class="siteCb" data-idx="${idx}" ${isChecked ? 'checked' : ''} onclick="onCbClick(event, ${idx})"></td>
        <td>
          <div class="dom-cell">
            <span class="avatar${s.has_auth_signal ? ' auth' : ''}">${escapeHtml(letter)}</span>
            <div>
              <div class="dom-title">${escapeHtml(s.base_domain)}</div>
              <details class="sub-details" onclick="event.stopPropagation()">
                <summary>${s.hosts.length} 个子域 · ${(s.cookie_names || []).length} 个 Cookie 名</summary>
                <div style="margin-top:5px;"><strong>子域：</strong>${hostPills}</div>
                <div style="margin-top:4px;"><strong>Cookie 名：</strong>${cookiePills || '-'}</div>
              </details>
            </div>
          </div>
        </td>
        <td>${badges}</td>
        <td>${cntHtml}</td>
        <td style="color:var(--muted);font-size:12.2px;">${escapeHtml(formatRelativeTime(s.last_active_ms))}</td>
      </tr>
    `;
  }).join('');

  tbody.innerHTML = rowsHtml;
  updateSummaryBar();
}

function toggleRange(idx, targetState, shiftKey) {
  if (shiftKey && lastClickedIdx >= 0 && lastClickedIdx < visibleList.length) {
    const lo = Math.min(lastClickedIdx, idx);
    const hi = Math.max(lastClickedIdx, idx);
    for (let i = lo; i <= hi; i++) {
      const bd = visibleList[i].base_domain;
      if (targetState) selectedDomains.add(bd); else selectedDomains.delete(bd);
    }
  } else {
    const bd = visibleList[idx].base_domain;
    if (targetState) selectedDomains.add(bd); else selectedDomains.delete(bd);
  }
  lastClickedIdx = idx;
  renderSitesTable();
}

function onCbClick(ev, idx) {
  ev.stopPropagation();
  toggleRange(idx, ev.target.checked, ev.shiftKey);
}

function onRowClick(ev, idx) {
  if (ev.target.closest('details') || ev.target.tagName === 'INPUT') return;
  const bd = visibleList[idx].base_domain;
  const nextState = !selectedDomains.has(bd);
  toggleRange(idx, nextState, ev.shiftKey);
}

function selectVisible(checked) {
  for (const s of visibleList) {
    if (checked) selectedDomains.add(s.base_domain); else selectedDomains.delete(s.base_domain);
  }
  renderSitesTable();
}

function invertVisible() {
  for (const s of visibleList) {
    if (selectedDomains.has(s.base_domain)) selectedDomains.delete(s.base_domain);
    else selectedDomains.add(s.base_domain);
  }
  renderSitesTable();
}

function selectPreset(mode) {
  if (mode === 'none') {
    selectedDomains.clear();
  } else if (mode === 'auth') {
    selectedDomains = new Set(allSites.filter(s => s.has_auth_signal && !s.is_tracker_domain).map(s => s.base_domain));
  } else if (mode === 'missing') {
    selectedDomains = new Set(allSites.filter(s => s.zen_existing_count === 0 && !s.is_tracker_domain).map(s => s.base_domain));
  }
  renderSitesTable();
}

function updateSummaryBar() {
  const includeSess = document.getElementById('includeSession').checked;
  let siteCnt = 0, pCnt = 0, sCnt = 0;
  for (const s of allSites) {
    if (!selectedDomains.has(s.base_domain)) continue;
    const usable = s.persistent_count + (includeSess ? s.session_count : 0);
    if (usable <= 0) continue;
    siteCnt++;
    pCnt += s.persistent_count;
    if (includeSess) sCnt += s.session_count;
  }
  const totalCookies = pCnt + sCnt;
  const sessNote = includeSess && sCnt > 0 ? `（含 ${pCnt} 条持久 + ${sCnt} 条会话）` : '';
  document.getElementById('selectionSummary').innerHTML =
    `已勾选 <strong>${siteCnt}</strong> / ${allSites.length} 个站点 · 预计处理 <strong>${totalCookies}</strong> 条 Cookie ${sessNote}`;
  document.getElementById('btnDryRun').disabled = (siteCnt === 0);
  document.getElementById('btnImport').disabled = (siteCnt === 0);
}

async function runAction(dryRun) {
  const checkedProfs = getCheckedArcProfiles();
  if (!checkedProfs.length) { setAlert('warn', '请至少勾选一个 Arc Profile。'); return; }
  const includeSess = document.getElementById('includeSession').checked;
  const chosenSites = allSites
    .filter(s => selectedDomains.has(s.base_domain) && (s.persistent_count + (includeSess ? s.session_count : 0)) > 0)
    .map(s => s.base_domain);
  if (!chosenSites.length) { setAlert('warn', '请至少勾选 1 个含有有效 Cookie 的站点。'); return; }

  setAlert('warn', dryRun
    ? `正在请求钥匙串解密并预演所选的 ${chosenSites.length} 个站点，请留意 macOS 钥匙串授权弹窗…`
    : `正在自动备份 Zen 并将所选 ${chosenSites.length} 个站点的 Cookie 写入 Zen，请稍候…`);

  try {
    const rep = await api('/api/import', {
      dry_run: dryRun,
      zen_profile: document.getElementById('zenProfile').value,
      arc_profiles: checkedProfs,
      selected_base_domains: chosenSites,
      conflict_policy: document.getElementById('conflictPolicy').value,
      include_session: includeSess,
      quit_zen: document.getElementById('autoQuitZen').checked,
      partitioned_mode: document.getElementById('convertPartitioned').checked ? 'convert' : 'skip'
    });
    setAlert('ok', dryRun
      ? `预演完成（共校验 ${chosenSites.length} 个所选站点，未修改任何 Zen 文件）！`
      : `成功导入所选 ${chosenSites.length} 个站点的 Cookie 并通过数据库完整性读回校验！现在可直接打开 Zen 验证登录态。`);
    renderReport(rep, chosenSites.length);
    if (!dryRun) {
      await refreshAll(document.getElementById('zenProfile').value);
    }
    document.getElementById('resultCard').scrollIntoView({ behavior: 'smooth', block: 'nearest' });
  } catch (e) {
    setAlert('err', e.message);
  }
}

async function runRollback() {
  if (!confirm('确定将目标 Zen Profile 的 cookies.sqlite 与 containers.json 回滚到最近一次导入前备份吗？')) return;
  try {
    const res = await api('/api/rollback', {
      zen_profile: document.getElementById('zenProfile').value,
      quit_zen: document.getElementById('autoQuitZen').checked
    });
    setAlert('ok', '已无损回滚至备份: ' + res.restored_from);
    await refreshAll(document.getElementById('zenProfile').value);
  } catch (e) {
    setAlert('err', e.message);
  }
}

function renderReport(rep, siteCount) {
  const card = document.getElementById('resultCard');
  card.style.display = 'block';
  document.getElementById('resultTitle').textContent = rep.dry_run
    ? `预演统计结果 (Dry-Run · 所选 ${siteCount} 个站点)`
    : `正式导入完成报告 (所选 ${siteCount} 个站点)`;
  const t = rep.totals;
  let html = `<p><strong>Schema 版本:</strong> v${rep.zen_schema_version} (${escapeHtml(rep.expiry_unit)})`;
  if (rep.backup_dir) html += ` · <strong>自动备份路径:</strong> <code>${escapeHtml(rep.backup_dir)}</code>`;
  if (rep.verified_target_total != null) html += ` · <strong>写入后 Zen 库内总条数:</strong> <strong>${rep.verified_target_total}</strong>`;
  html += `</p><p><strong>处理汇总:</strong> 新增 <strong>${t.added}</strong> 条 · 更新 <strong>${t.updated}</strong> 条 · 保留较新/已有 ${t.skipped_existing} 条 · 未勾选站点跳过 ${t.skipped_domain_filter} 条 · 解密失败 ${t.decrypt_failed + t.v20_unsupported} 条</p>`;
  html += `<table><thead><tr><th>Arc Profile</th><th>目标 Zen 容器</th><th>新增</th><th>更新</th><th>保留已有</th><th>命中站点明细 (Top 12)</th></tr></thead><tbody>`;
  for (const st of rep.profile_stats) {
    const top = Object.entries(st.domain_counts || {}).sort((a,b) => b[1]-a[1]).slice(0,12).map(([d,c]) => `<span class="pill auth-cookie">${escapeHtml(d)} (${c})</span>`).join('');
    html += `<tr><td>${escapeHtml(st.arc_display_name)}</td><td>${escapeHtml(st.container_name)} (#${st.user_context_id})</td><td><strong>${st.added}</strong></td><td><strong>${st.updated}</strong></td><td>${st.skipped_existing}</td><td>${top || '-'}</td></tr>`;
  }
  html += `</tbody></table>`;
  document.getElementById('resultSummary').innerHTML = html;
}

refreshAll();
</script>
</body>
</html>
"""


def create_gui_http_server(
    arc_path: Optional[str] = None,
    zen_path: Optional[str] = None,
    port: int = 0,
) -> Tuple[http.server.ThreadingHTTPServer, str]:
    csrf_token = secrets.token_urlsafe(24)
    rendered_html = GUI_TEMPLATE.replace("__CSRF_TOKEN__", json.dumps(csrf_token))

    class Handler(http.server.BaseHTTPRequestHandler):
        def log_message(self, fmt: str, *args: Any) -> None:
            return

        def _send_json(self, status: int, payload: Dict[str, Any]) -> None:
            body = json.dumps(payload, ensure_ascii=False).encode("utf-8")
            self.send_response(status)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Cache-Control", "no-store")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)

        def do_GET(self) -> None:
            if self.path != "/":
                self.send_error(404)
                return
            body = rendered_html.encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Cache-Control", "no-store")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)

        def do_POST(self) -> None:
            if self.headers.get("X-Arc2Zen-Token") != csrf_token:
                self._send_json(403, {"error": "Invalid CSRF token"})
                return
            length = int(self.headers.get("Content-Length") or 0)
            req = json.loads(self.rfile.read(length).decode("utf-8")) if length > 0 else {}
            try:
                if self.path == "/api/scan":
                    arc_root = resolve_arc_root(arc_path)
                    arc_profs = discover_arc_profiles(arc_root)
                    zen_profs = discover_zen_profiles(zen_path)
                    sel_zen = select_zen_profile(zen_profs, req.get("zen_profile"))
                    mappings = build_profile_mappings(arc_profs, sel_zen)
                    m_by_dir = {m.arc_dir_name: m for m in mappings}
                    rows = []
                    for ap in arc_profs:
                        m = m_by_dir[ap.dir_name]
                        rows.append(
                            {
                                "dir_name": ap.dir_name,
                                "display_name": ap.display_name,
                                "spaces": ap.space_names,
                                "total_rows": ap.total_rows,
                                "encrypted_rows": ap.encrypted_rows,
                                "user_context_id": m.user_context_id,
                                "container_name": m.container_name,
                                "match_reason": m.match_reason,
                                "needs_creation": m.needs_container_creation,
                            }
                        )
                    self._send_json(
                        200,
                        {
                            "arc_root": str(arc_root),
                            "selected_zen_path": str(sel_zen.path),
                            "zen_running": is_zen_running(sel_zen.path),
                            "zen_profiles": [
                                {"name": zp.name, "path": str(zp.path), "schema_version": zp.schema_version, "running": is_zen_running(zp.path)}
                                for zp in zen_profs
                            ],
                            "rows": rows,
                        },
                    )
                elif self.path == "/api/sites":
                    arc_root = resolve_arc_root(arc_path)
                    arc_profs = discover_arc_profiles(arc_root)
                    prof_filter = req.get("arc_profiles")
                    if prof_filter:
                        lowered = {str(x).lower() for x in prof_filter}
                        arc_profs = [p for p in arc_profs if p.dir_name.lower() in lowered or p.display_name.lower() in lowered]
                    zen_profs = discover_zen_profiles(zen_path)
                    sel_zen = select_zen_profile(zen_profs, req.get("zen_profile"))
                    catalog = scan_site_catalog(arc_profs, sel_zen)
                    self._send_json(
                        200,
                        {"sites": [dataclasses.asdict(s) for s in catalog]},
                    )
                elif self.path == "/api/import":
                    sel_bds = req.get("selected_base_domains")
                    rep = run_cookie_migration(
                        arc_path=arc_path,
                        zen_path=zen_path,
                        zen_profile_selector=req.get("zen_profile"),
                        arc_profile_filters=req.get("arc_profiles") or (),
                        domain_filters=req.get("domains") or (),
                        selected_base_domains=sel_bds if sel_bds is not None else None,
                        conflict_policy=req.get("conflict_policy") or "newer",
                        include_session=bool(req.get("include_session")),
                        partitioned_mode=req.get("partitioned_mode") or "convert",
                        dry_run=bool(req.get("dry_run")),
                        quit_zen=bool(req.get("quit_zen")),
                    )
                    self._send_json(
                        200,
                        {
                            "dry_run": rep.dry_run,
                            "zen_schema_version": rep.zen_schema_version,
                            "expiry_unit": rep.expiry_unit,
                            "backup_dir": rep.backup_dir,
                            "verified_target_total": rep.verified_target_total,
                            "totals": rep.summary_totals(),
                            "profile_stats": [dataclasses.asdict(s) for s in rep.profile_stats],
                        },
                    )
                elif self.path == "/api/rollback":
                    zen_profs = discover_zen_profiles(zen_path)
                    sel_zen = select_zen_profile(zen_profs, req.get("zen_profile"))
                    restored = rollback_zen_backup(sel_zen, quit_zen=bool(req.get("quit_zen")))
                    self._send_json(200, {"restored_from": str(restored)})
                else:
                    self._send_json(404, {"error": "Unknown endpoint"})
            except MigrationError as exc:
                self._send_json(400, {"error": str(exc), "code": exc.code})
            except Exception as exc:
                self._send_json(500, {"error": f"内部错误: {exc}"})

    server = http.server.ThreadingHTTPServer(("127.0.0.1", port), Handler)
    return server, csrf_token


def launch_local_gui(
    arc_path: Optional[str] = None,
    zen_path: Optional[str] = None,
    port: int = 0,
    open_browser: bool = True,
) -> int:
    server, _ = create_gui_http_server(arc_path=arc_path, zen_path=zen_path, port=port)
    actual_port = server.server_address[1]
    url = f"http://127.0.0.1:{actual_port}/"
    print(f"已启动本地可视化站点筛选迁移面板: {url}", flush=True)
    print("按 Ctrl+C 可随时停止服务。", flush=True)
    if open_browser:
        try:
            webbrowser.open(url)
        except Exception:
            pass
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\n已关闭本地迁移面板。")
    finally:
        server.server_close()
    return 0


# ---------------------------------------------------------------------------
# CLI Entrypoint
# ---------------------------------------------------------------------------

def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="arc2zen_cookies.py",
        description="对照 Ardia 浏览器开源架构，支持可视化筛选站点并将 Arc 各 Profile 的 Cookie 无缝导入 Zen 浏览器对应容器。",
    )
    parser.add_argument("--arc", help="自定义 Arc 数据根目录 (默认自动检测 ~/Library/Application Support/Arc)")
    parser.add_argument("--zen", help="自定义 Zen 配置根目录或具体 Profile 目录")
    parser.add_argument("--zen-profile", help="当存在多个 Zen Profile 时指定目标名称或目录名")
    parser.add_argument("--gui", action="store_true", help="启动本地浏览器可视化站点筛选与迁移面板 (127.0.0.1)")
    parser.add_argument("--port", type=int, default=0, help="配合 --gui 指定本地监听端口 (默认随机空闲端口)")
    parser.add_argument("--no-open", action="store_true", help="配合 --gui 启动时不自动弹出浏览器窗口")
    parser.add_argument("--version", action="version", version=f"%(prog)s {TOOL_VERSION}")

    sub = parser.add_subparsers(dest="command")

    p_scan = sub.add_parser("scan", help="扫描本地 Arc 与 Zen 配置及容器对齐映射（不触发钥匙串弹窗）")
    p_scan.add_argument("--json", action="store_true", help="以 JSON 输出扫描结果")

    p_sites = sub.add_parser("sites", help="免钥匙串列出 Arc 内所有有效站点、疑似登录态标记及与 Zen 的对比状态")
    p_sites.add_argument("--only-auth", action="store_true", help="仅显示疑似含有登录态 Cookie 的站点")
    p_sites.add_argument("--missing-in-zen", action="store_true", help="仅显示 Zen 当前尚未拥有 Cookie 的站点")
    p_sites.add_argument("--hide-trackers", action="store_true", help="隐藏纯广告/统计追踪域名")
    p_sites.add_argument("--search", help="按域名或 Cookie 名关键字过滤")
    p_sites.add_argument("--limit", type=int, default=60, help="终端表格最多显示行数 (0 表示不限制，默认 60)")
    p_sites.add_argument("--json", action="store_true", help="以 JSON 输出站点目录（不含任何 Cookie 值）")

    p_imp = sub.add_parser("import", help="解密 Arc Cookie 并按条件导入到 Zen 浏览器")
    p_imp.add_argument("--dry-run", action="store_true", help="仅在内存中预演解密与冲突统计，不写入 Zen")
    p_imp.add_argument("--yes", "-y", action="store_true", help="跳过交互确认直接执行")
    p_imp.add_argument("--quit-zen", action="store_true", help="若 Zen 正在运行，先自动优雅退出 Zen")
    p_imp.add_argument("--arc-profile", action="append", default=[], help="仅导入指定的 Arc Profile")
    p_imp.add_argument("--domain", action="append", default=[], help="仅导入匹配的站点域名及其子域名 (可重复或逗号分隔)")
    p_imp.add_argument("--exclude-domain", action="append", default=[], help="排除匹配的站点域名及其子域名")
    p_imp.add_argument("--only-auth-sites", action="store_true", help="仅导入包含登录态特征 Cookie 的站点")
    p_imp.add_argument("--skip-trackers", action="store_true", help="自动跳过纯广告/统计追踪域名")
    p_imp.add_argument("--conflict", choices=("newer", "overwrite", "skip"), default="newer", help="同键 Cookie 冲突策略")
    p_imp.add_argument("--container-map", help="手动指定 Arc Profile 到 Zen userContextId 的映射")
    p_imp.add_argument("--single-container", type=int, help="将所有选中的 Arc Profile 统一导入同一个 Zen userContextId")
    p_imp.add_argument("--no-auto-containers", action="store_true", help="禁止为额外的 Arc Profile 自动创建新的 Zen 容器")
    p_imp.add_argument("--include-session", action="store_true", help="同时迁移无固定过期时间的会话级 Cookie")
    p_imp.add_argument("--session-ttl-hours", type=float, default=24.0, help="会话 Cookie 的缓冲有效期小时数")
    p_imp.add_argument("--partitioned", choices=("convert", "skip"), default="convert", help="CHIPS 分区 Cookie 处理方式")
    p_imp.add_argument("--json", action="store_true", help="以 JSON 输出导入统计报告（不含任何敏感值）")

    p_rb = sub.add_parser("rollback", help="一键回滚 Zen 的 cookies.sqlite 与 containers.json 到导入前备份")
    p_rb.add_argument("--backup-dir", help="指定具体备份目录（默认恢复最新一次备份）")
    p_rb.add_argument("--list", action="store_true", help="仅列出所有历史备份")
    p_rb.add_argument("--quit-zen", action="store_true", help="回滚前自动优雅退出运行中的 Zen")

    return parser


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = build_arg_parser()
    args = parser.parse_args(argv)

    if args.gui:
        return launch_local_gui(
            arc_path=args.arc,
            zen_path=args.zen,
            port=args.port,
            open_browser=not args.no_open,
        )

    try:
        if args.command is None:
            arc_root = resolve_arc_root(args.arc)
            arc_profs = discover_arc_profiles(arc_root)
            zen_profs = discover_zen_profiles(args.zen)
            sel_zen = select_zen_profile(zen_profs, args.zen_profile)
            mappings = build_profile_mappings(arc_profs, sel_zen)
            print_scan_overview(arc_root, arc_profs, zen_profs, sel_zen, mappings)

            if not sys.stdin.isatty():
                print("提示: 可使用 `--gui` 打开可视化站点筛选面板，或使用 `sites`、`scan`、`import` 子命令。")
                return 0

            mode = input("请选择操作: [1] 启动可视化站点筛选面板 (--gui, 推荐)  [2] 终端全量预演并导入  [q] 退出 (默认 1): ").strip().lower()
            if mode in ("", "1", "g", "gui"):
                return launch_local_gui(arc_path=args.arc, zen_path=args.zen)
            if mode == "q":
                return 0

            dry_rep = run_cookie_migration(arc_path=args.arc, zen_path=args.zen, zen_profile_selector=args.zen_profile, dry_run=True)
            print_import_report(dry_rep)
            go = input("确认立即备份 Zen 并正式导入以上 Cookie 吗? [y/N]: ").strip().lower()
            if go not in ("y", "yes"):
                print("已取消写入。")
                return 0
            rep = run_cookie_migration(arc_path=args.arc, zen_path=args.zen, zen_profile_selector=args.zen_profile, dry_run=False, quit_zen=True)
            print_import_report(rep)
            return 0

        if args.command == "scan":
            arc_root = resolve_arc_root(args.arc)
            arc_profs = discover_arc_profiles(arc_root)
            zen_profs = discover_zen_profiles(args.zen)
            sel_zen = select_zen_profile(zen_profs, args.zen_profile)
            mappings = build_profile_mappings(arc_profs, sel_zen)
            if args.json:
                payload = {
                    "arc_root": str(arc_root),
                    "arc_profiles": [
                        {
                            "dir_name": p.dir_name,
                            "display_name": p.display_name,
                            "account_email": p.account_email,
                            "spaces": p.space_names,
                            "total_rows": p.total_rows,
                            "encrypted_rows": p.encrypted_rows,
                        }
                        for p in arc_profs
                    ],
                    "selected_zen_profile": str(sel_zen.path),
                    "zen_schema_version": sel_zen.schema_version,
                    "zen_running": is_zen_running(sel_zen.path),
                    "mappings": [dataclasses.asdict(m) for m in mappings],
                }
                print(json.dumps(payload, indent=2, ensure_ascii=False))
            else:
                print_scan_overview(arc_root, arc_profs, zen_profs, sel_zen, mappings)
            return 0

        if args.command == "sites":
            arc_root = resolve_arc_root(args.arc)
            arc_profs = discover_arc_profiles(arc_root)
            zen_profs = discover_zen_profiles(args.zen)
            sel_zen = select_zen_profile(zen_profs, args.zen_profile)
            catalog = scan_site_catalog(arc_profs, sel_zen)
            if args.only_auth:
                catalog = [s for s in catalog if s.has_auth_signal]
            if args.missing_in_zen:
                catalog = [s for s in catalog if s.zen_existing_count == 0]
            if args.hide_trackers:
                catalog = [s for s in catalog if not s.is_tracker_domain]
            if args.search:
                kw = args.search.strip().lower()
                catalog = [
                    s for s in catalog
                    if kw in s.base_domain.lower()
                    or any(kw in h.lower() for h in s.hosts)
                    or any(kw in n.lower() for n in s.cookie_names)
                ]
            if args.json:
                print(json.dumps([dataclasses.asdict(s) for s in catalog], indent=2, ensure_ascii=False))
            else:
                print_sites_table(catalog, limit=args.limit)
            return 0

        if args.command == "import":
            cmap = parse_container_map_arg(args.container_map)
            domains: List[str] = []
            for d_item in args.domain:
                domains.extend([x.strip() for x in d_item.split(",") if x.strip()])
            excl_domains: List[str] = []
            for e_item in args.exclude_domain:
                excl_domains.extend([x.strip() for x in e_item.split(",") if x.strip()])

            if not args.dry_run and not args.yes and sys.stdin.isatty():
                arc_root = resolve_arc_root(args.arc)
                arc_profs = discover_arc_profiles(arc_root)
                zen_profs = discover_zen_profiles(args.zen)
                sel_zen = select_zen_profile(zen_profs, args.zen_profile)
                mappings = build_profile_mappings(
                    arc_profs, sel_zen, explicit_map=cmap, single_container=args.single_container, auto_create_containers=not args.no_auto_containers
                )
                print_scan_overview(arc_root, arc_profs, zen_profs, sel_zen, mappings)
                confirm = input("确认备份 Zen 并执行导入吗? [y/N]: ").strip().lower()
                if confirm not in ("y", "yes"):
                    print("已取消。")
                    return 0

            rep = run_cookie_migration(
                arc_path=args.arc,
                zen_path=args.zen,
                zen_profile_selector=args.zen_profile,
                arc_profile_filters=args.arc_profile,
                domain_filters=domains,
                exclude_domain_filters=excl_domains,
                only_auth_sites=args.only_auth_sites,
                skip_tracker_domains=args.skip_trackers,
                container_map=cmap,
                single_container=args.single_container,
                auto_create_containers=not args.no_auto_containers,
                conflict_policy=args.conflict,
                include_session=args.include_session,
                session_ttl_hours=args.session_ttl_hours,
                partitioned_mode=args.partitioned,
                dry_run=args.dry_run,
                quit_zen=args.quit_zen,
            )
            if args.json:
                print(
                    json.dumps(
                        {
                            "dry_run": rep.dry_run,
                            "arc_root": rep.arc_root,
                            "zen_profile": rep.zen_profile,
                            "zen_schema_version": rep.zen_schema_version,
                            "expiry_unit": rep.expiry_unit,
                            "backup_dir": rep.backup_dir,
                            "verified_target_total": rep.verified_target_total,
                            "totals": rep.summary_totals(),
                            "profile_stats": [dataclasses.asdict(s) for s in rep.profile_stats],
                        },
                        indent=2,
                        ensure_ascii=False,
                    )
                )
            else:
                print_import_report(rep)
            return 0

        if args.command == "rollback":
            zen_profs = discover_zen_profiles(args.zen)
            sel_zen = select_zen_profile(zen_profs, args.zen_profile)
            if args.list:
                bks = list_zen_backups(sel_zen)
                if not bks:
                    print(f"当前 Zen Profile ({sel_zen.path}) 暂无备份记录。")
                else:
                    print(f"可用备份列表 ({sel_zen.path}):")
                    for b in bks:
                        print(f"  - {b}")
                return 0
            target_bk = Path(args.backup_dir).expanduser().resolve() if args.backup_dir else None
            restored = rollback_zen_backup(sel_zen, backup_dir=target_bk, quit_zen=args.quit_zen)
            print(f"已成功从备份恢复 Zen Cookie 与容器配置: {restored}")
            return 0

        parser.print_help()
        return 1

    except MigrationError as exc:
        print(f"\n[错误/{exc.code}] {exc}", file=sys.stderr)
        return 2
    except KeyboardInterrupt:
        print("\n操作已中断。", file=sys.stderr)
        return 130


if __name__ == "__main__":
    sys.exit(main())
