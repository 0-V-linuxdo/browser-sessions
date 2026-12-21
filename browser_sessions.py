#!/usr/bin/env python3
"""
browser_sessions.py — Universal Chromium & Firefox/Gecko Session Migrator & Archive Tool (v0.2.2)
Supports Google Chrome, Arc, Brave, Microsoft Edge, Helium, Dia, Vivaldi & Chromium
  -> Mozilla Firefox, Zen Browser, Floorp, LibreWolf & Waterfox.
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
import threading
import ctypes.util
import dataclasses
import datetime as dt
import errno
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
from typing import Any, Callable, Dict, List, Optional, Sequence, Set, Tuple, Union


TOOL_VERSION = "0.2.15"

_LONE_SURROGATE_RE = re.compile(r"[\ud800-\udfff]")


def _json_dumps_utf8_safe(obj: Any, **kwargs: Any) -> str:
    kw = dict(kwargs)
    kw.setdefault("ensure_ascii", False)
    s = json.dumps(obj, **kw)
    if _LONE_SURROGATE_RE.search(s):
        s = _LONE_SURROGATE_RE.sub(lambda m: f"\\u{ord(m.group(0)):04x}", s)
    return s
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


EXACT_AUTH_LS_KEYS_LOWER: Set[str] = {
    "token", "tokens", "multiaccountstore", "user_id_cache", "email_cache",
    "user_auth", "auth_key_fingerprint", "tt-global-state",
    "account1", "account2", "account3", "account4",
    "access_token", "accesstoken", "refresh_token", "refreshtoken",
    "id_token", "idtoken", "auth_token", "authtoken", "jwt",
    "session", "session_token", "user_session", "clerk-db-jwt",
    "supabase.auth.token", "reduxpersist:auth", "persist:auth",
}

NOISY_LS_KEY_PREFIXES_LOWER: Tuple[str, ...] = (
    "loglevel:", "debug", "theme", "lang", "locale", "i18n", "font",
    "amplitude", "mixpanel", "intercom", "sentry", "statsig", "growthbook",
    "apexexperiment", "experiment", "featureflag", "flcache__", "stylebot",
)

AUTH_LS_KEY_RE = re.compile(
    r"(?:^dc[1-9]_auth_key$|^firebase:authuser:|^@@auth0spajs@@|^msal\..*token|"
    r"cognitoidentityserviceprovider\..*\.(?:idtoken|accesstoken|refreshtoken)$|"
    r"(?:^|[_.:-])(auth_?token|access_?token|refresh_?token|id_?token|session_?token|jwt|sso_?token)(?:$|[_.:-]))",
    re.IGNORECASE,
)


def is_likely_auth_local_storage_key(key: str) -> bool:
    """Heuristically detect SPA / WebSocket auth tokens stored in DOM Local Storage."""
    k = (key or "").strip()
    if not k:
        return False
    low = k.lower()
    if low in EXACT_AUTH_LS_KEYS_LOWER:
        return True
    if low.startswith(NOISY_LS_KEY_PREFIXES_LOWER):
        return False
    return bool(AUTH_LS_KEY_RE.search(low))


class MigrationError(Exception):
    def __init__(self, message: str, code: str = "migration_error") -> None:
        super().__init__(message)
        self.code = code


# Zero-false-positive transient WAF / bot-defense fingerprint cookies bound to Chromium UA/TLS/H2
WAF_TRANSIENT_EXACT_NAMES: Set[str] = {
    "cf_clearance",
    "__cf_bm",
    "__cfseq",
    "_cfuvid",
    "__cfruid",
    "cf_ob_info",
    "cf_use_ob",
    "_abck",
    "ak_bmsc",
    "bm_sz",
    "bm_sv",
    "bm_mi",
    "bm_so",
    "bm_s",
    "bm_sc",
    "acw_sc__v2",
    "acw_sc__v3",
    "acw_tc",
    "ssxmod_itna",
    "ssxmod_itna2",
    "ssxmod_itna3",
    "aws-waf-token",
    "datadome",
    "_px",
    "_px2",
    "_px3",
    "_pxde",
    "_pxvid",
    "_pxhd",
    "pxcts",
    "KP_UIDz",
    "KP_UIDz-ssn",
    "reese84",
    "___utmvc",
    "___utmva",
    "___utmvb",
    "TSPD_101",
    "TSPD_101_DID",
}
WAF_TRANSIENT_LOWER_NAMES: Set[str] = {x.lower() for x in WAF_TRANSIENT_EXACT_NAMES}
WAF_TRANSIENT_PREFIXES: Tuple[str, ...] = (
    "cf_chl_",
    "__cfseq_",
    "incap_ses_",
    "visid_incap_",
)

SSO_TIER1_COHORT_GROUPS: Tuple[Tuple[str, ...], ...] = (
    ("chatgpt.com", "openai.com"),
    ("claude.ai", "anthropic.com", "claude.com"),
    ("google.com", "youtube.com"),
    ("live.com", "outlook.com", "microsoft.com"),
    ("microsoftonline.com", "office.com", "sharepoint.com"),
    ("x.com", "twitter.com"),
    ("kimi.com", "kimi.ai", "moonshot.cn"),
    ("icloud.com", "apple.com"),
    ("taobao.com", "tmall.com"),
    ("qq.com", "weiyun.com"),
    ("atlassian.com", "atlassian.net", "trello.com", "bitbucket.org"),
    ("steampowered.com", "steamcommunity.com"),
    ("stackoverflow.com", "stackexchange.com"),
    ("jd.com", "jd.hk", "3.cn"),
    ("weibo.com", "weibo.cn", "sina.com.cn"),
    ("proton.me", "protonmail.com"),
    ("wikipedia.org", "wikimedia.org", "wikidata.org"),
    ("facebook.com", "messenger.com"),
    ("instagram.com", "threads.net", "threads.com"),
    ("discord.com", "discordapp.com", "discord.gg"),
)

SSO_TIER2_COHORT_GROUPS: Tuple[Tuple[str, ...], ...] = (
    ("feishu.cn", "larksuite.com", "larkoffice.com"),
    ("taobao.com", "tmall.com", "aliyun.com", "1688.com"),
    ("qq.com", "tencent.com"),
)


def is_transient_waf_cookie(name: str) -> bool:
    if not name:
        return False
    if name in WAF_TRANSIENT_EXACT_NAMES:
        return True
    low = name.strip().lower()
    if low in ("cf_authorization", "cf_appsession"):
        return False
    if low in WAF_TRANSIENT_LOWER_NAMES:
        return True
    return low.startswith(WAF_TRANSIENT_PREFIXES)


def is_cross_engine_bound_cookie(host: str, name: str) -> bool:
    """Return True for device/engine-bound cookies (such as Discord's `dbind`) that must be stripped on cross-engine migrations."""
    if not name or name.strip().lower() != "dbind":
        return False
    clean_h = strip_brackets_and_dots(host).lower()
    return compute_base_domain(clean_h) == "discord.com"


def _filter_preserved_cookie_batches(
    batches: Sequence[Tuple[List[Any], Any]],
    preserved_bds: Set[str],
) -> List[Tuple[List[Any], Any]]:
    if not preserved_bds:
        return list(batches)
    skip_bds: Set[str] = set(preserved_bds)
    for bd in list(preserved_bds):
        t1, _ = get_sso_companion_domains(bd)
        skip_bds.update(t1)
    out: List[Tuple[List[Any], Any]] = []
    for cks, st in batches:
        kept = []
        for c in cks:
            if c.base_domain in skip_bds:
                st.skipped_existing += 1
            else:
                kept.append(c)
        out.append((kept, st))
    return out


def get_sso_companion_domains(base_domain: str) -> Tuple[List[str], List[str]]:
    bd = strip_brackets_and_dots(base_domain)
    t1: Set[str] = set()
    t2: Set[str] = set()
    for grp in SSO_TIER1_COHORT_GROUPS:
        if bd in grp:
            t1.update(d for d in grp if d != bd)
    for grp in SSO_TIER2_COHORT_GROUPS:
        if bd in grp:
            t2.update(d for d in grp if d != bd and d not in t1)
    return sorted(t1), sorted(t2)


def expand_domain_filters_with_sso(domains: Sequence[str]) -> List[str]:
    if not domains:
        return []
    out: List[str] = []
    seen: Set[str] = set()
    for raw_d in domains:
        clean = raw_d.strip()
        if not clean:
            continue
        low = clean.lower()
        if low not in seen:
            seen.add(low)
            out.append(clean)
        bd = compute_base_domain(low)
        if bd:
            t1, _ = get_sso_companion_domains(bd)
            for peer in t1:
                if peer not in seen:
                    seen.add(peer)
                    out.append(peer)
    return out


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
    ls_origins_count: int = 0
    ls_keys_count: int = 0
    firebase_idb_origins_count: int = 0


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
    ls_origins: List[str] = dataclasses.field(default_factory=list)
    ls_key_count: int = 0
    ls_auth_keys: List[str] = dataclasses.field(default_factory=list)
    zen_ls_key_count: int = 0
    is_dbsc_risk: bool = False
    waf_cookie_count: int = 0
    idb_auth_keys: List[str] = dataclasses.field(default_factory=list)
    zen_idb_exists: bool = False
    sso_linked_domains: List[str] = dataclasses.field(default_factory=list)
    sso_optional_domains: List[str] = dataclasses.field(default_factory=list)
    non_waf_unpart_persistent_count: int = 0
    non_waf_unpart_session_count: int = 0
    non_waf_part_persistent_count: int = 0
    non_waf_part_session_count: int = 0
    waf_unpart_persistent_count: int = 0
    waf_unpart_session_count: int = 0
    waf_part_persistent_count: int = 0
    waf_part_session_count: int = 0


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
    purged_stale: int = 0
    skipped_waf: int = 0
    purged_waf: int = 0
    ls_origins_written: int = 0
    ls_keys_added: int = 0
    ls_keys_updated: int = 0
    ls_keys_skipped: int = 0
    idb_origins_written: int = 0
    idb_records_written: int = 0
    telegram_idb_cleaned: int = 0
    extensions_installed: int = 0
    extensions_updated: int = 0
    extensions_skipped: int = 0
    ext_storage_keys_written: int = 0
    ext_idb_items_written: int = 0
    warnings: List[str] = dataclasses.field(default_factory=list)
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
    target_was_running: bool = False
    target_relaunched: bool = False
    extension_results: List[Dict[str, Any]] = dataclasses.field(default_factory=list)
    pending_extension_guide: Optional[str] = None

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
            "purged_stale",
            "skipped_waf",
            "purged_waf",
            "ls_origins_written",
            "ls_keys_added",
            "ls_keys_updated",
            "ls_keys_skipped",
            "idb_origins_written",
            "idb_records_written",
            "telegram_idb_cleaned",
            "extensions_installed",
            "extensions_updated",
            "extensions_skipped",
            "ext_storage_keys_written",
            "ext_idb_items_written",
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
        if len(out) + lit_len > expected_size:
            raise ValueError("mozLz4 literal exceeds declared uncompressed size")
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
        if len(out) + match_len > expected_size:
            raise ValueError("mozLz4 match exceeds declared uncompressed size")
        start = len(out) - offset
        if offset >= match_len:
            out.extend(out[start : start + match_len])
        else:
            for i in range(match_len):
                out.append(out[start + i])

    if len(out) != expected_size:
        raise ValueError(f"mozLz4 uncompressed size mismatch: got {len(out)}, expected {expected_size}")
    return bytes(out)


def compress_mozlz4_literals(raw: bytes) -> bytes:
    """Encode raw bytes into a valid single-block Mozilla `mozLz40\\0` payload (zero external deps)."""
    n = len(raw)
    out = bytearray(b"mozLz40\x00" + struct.pack("<I", n))
    if n == 0:
        return bytes(out)
    if n < 15:
        out.append(n << 4)
    else:
        out.append(0xF0)
        rem = n - 15
        while rem >= 255:
            out.append(255)
            rem -= 255
        out.append(rem)
    out.extend(raw)
    return bytes(out)


# ---------------------------------------------------------------------------
# Domain / eTLD+1 / CHIPS OriginAttributes Helpers
# ---------------------------------------------------------------------------

def strip_brackets_and_dots(host: str) -> str:
    h = host.strip().lower().strip(".")
    if h.startswith("[") and h.endswith("]"):
        h = h[1:-1].strip(".")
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
        def _stat_sig(base_p: Path) -> Tuple[Tuple[str, bool, int, int, int], ...]:
            out_s: List[Tuple[str, bool, int, int, int]] = []
            for sfx in ("", "-wal", "-journal"):
                cand_p = Path(str(base_p) + sfx) if sfx else base_p
                try:
                    st = cand_p.stat()
                    out_s.append((sfx, True, int(st.st_ino), int(st.st_size), int(st.st_mtime_ns)))
                except FileNotFoundError:
                    out_s.append((sfx, False, 0, 0, 0))
            return tuple(out_s)

        last_db_err: Optional[Exception] = None
        for attempt in range(4):
            try:
                sig_before = _stat_sig(real_src)
                for sfx in ("-wal", "-journal", "-shm"):
                    Path(str(dst) + sfx).unlink(missing_ok=True)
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
                sig_after = _stat_sig(real_src)
                if sig_before != sig_after and attempt < 3:
                    time.sleep(0.05 * (attempt + 1))
                    continue
                v_conn = sqlite3.connect(str(dst), timeout=1.5)
                try:
                    v_conn.execute("SELECT COUNT(*) FROM sqlite_master").fetchone()
                finally:
                    v_conn.close()
                last_db_err = None
                break
            except PermissionError as exc:
                self._cleanup()
                raise MigrationError(
                    f"权限不足，无法读取 {self.source_db}。如被 macOS 拦截，请在系统设置中为终端授予“完全磁盘访问权限”。",
                    "db_permission",
                ) from exc
            except sqlite3.DatabaseError as db_exc:
                last_db_err = db_exc
                if attempt < 3:
                    time.sleep(0.06 * (attempt + 1))
                    continue
            except OSError as exc:
                if attempt < 3 and getattr(exc, "errno", None) in (errno.ENOENT, errno.EBUSY, errno.EAGAIN):
                    time.sleep(0.05 * (attempt + 1))
                    continue
                self._cleanup()
                raise MigrationError(f"创建数据库快照失败 ({self.source_db}): {exc}", "db_snapshot_failed") from exc
        if last_db_err is not None:
            self._cleanup()
            raise MigrationError(f"数据库快照校验失败 ({self.source_db}): {last_db_err}", "db_snapshot_failed") from last_db_err
        self.db_path = dst
        return dst

    @staticmethod
    def connect_readonly(snap_path: Path) -> sqlite3.Connection:
        conn = sqlite3.connect(str(snap_path), timeout=2.0)
        try:
            conn.execute("PRAGMA query_only = ON")
        except sqlite3.Error:
            pass
        return conn

    def _cleanup(self) -> None:
        if self._tmp_dir and self._tmp_dir.exists():
            shutil.rmtree(self._tmp_dir, ignore_errors=True)
        self._tmp_dir = None

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self._cleanup()


# ---------------------------------------------------------------------------
# Keychain-Free Site Catalog Scanner (Powers Visual Site Picker & `sites` CLI)
# ---------------------------------------------------------------------------

GECKO_QUOTA_REPLACE_CHARS_RE = re.compile(r'[\x00-\x1f/:*?"<>|\\]')


@dataclasses.dataclass
class GeckoOriginSpec:
    canonical_origin: str
    full_origin: str
    suffix: str
    group: str
    dir_name: str


def _read_varint(buf: bytes, pos: int, limit: Optional[int] = None) -> Tuple[int, int]:
    end = len(buf) if limit is None else limit
    res = 0
    shift = 0
    while pos < end:
        b = buf[pos]
        pos += 1
        res |= (b & 0x7F) << shift
        if not (b & 0x80):
            return res, pos
        shift += 7
        if shift > 63:
            raise ValueError("Varint overflow")
    raise ValueError("Truncated varint")


def snappy_decompress(src: bytes) -> bytes:
    n = len(src)
    if not n:
        return b""
    uncomp_len, pos = _read_varint(src, 0, n)
    if uncomp_len > 256 * 1024 * 1024:
        raise ValueError(f"Oversized Snappy block ({uncomp_len} bytes)")
    if uncomp_len == 0:
        return b""
    out = bytearray()
    extend = out.extend
    from_bytes = int.from_bytes
    op = 0
    while pos < n:
        tag = src[pos]
        pos += 1
        ttype = tag & 0x03
        if ttype == 0:
            length_code = tag >> 2
            if length_code < 60:
                lit_len = length_code + 1
            elif length_code == 60:
                if pos >= n:
                    raise ValueError("Truncated Snappy literal length")
                lit_len = src[pos] + 1
                pos += 1
            elif length_code == 61:
                if pos + 2 > n:
                    raise ValueError("Truncated Snappy literal length")
                lit_len = (src[pos] | (src[pos + 1] << 8)) + 1
                pos += 2
            else:
                extra = length_code - 59
                if pos + extra > n:
                    raise ValueError("Truncated Snappy literal length")
                lit_len = from_bytes(src[pos : pos + extra], "little") + 1
                pos += extra
            end_pos = pos + lit_len
            if end_pos > n:
                raise ValueError("Truncated Snappy literal payload")
            if op + lit_len > uncomp_len:
                raise ValueError("Snappy literal exceeds declared uncompressed length")
            extend(src[pos:end_pos])
            pos = end_pos
            op += lit_len
        else:
            if ttype == 1:
                if pos >= n:
                    raise ValueError("Truncated Snappy copy-1")
                length = ((tag >> 2) & 0x07) + 4
                offset = ((tag & 0xE0) << 3) | src[pos]
                pos += 1
            elif ttype == 2:
                if pos + 2 > n:
                    raise ValueError("Truncated Snappy copy-2")
                length = (tag >> 2) + 1
                offset = src[pos] | (src[pos + 1] << 8)
                pos += 2
            else:
                if pos + 4 > n:
                    raise ValueError("Truncated Snappy copy-4")
                length = (tag >> 2) + 1
                offset = from_bytes(src[pos : pos + 4], "little")
                pos += 4
            if offset <= 0 or offset > op:
                raise ValueError(f"Invalid Snappy offset {offset}")
            if op + length > uncomp_len:
                raise ValueError("Snappy match exceeds declared uncompressed length")
            start = op - offset
            if length <= offset:
                extend(out[start : start + length])
            else:
                chunk = bytes(out[start:])
                q, r = divmod(length, offset)
                if q:
                    extend(chunk * q)
                if r:
                    extend(chunk[:r])
            op += length
    if op != uncomp_len:
        raise ValueError(f"Snappy size mismatch: {op} != {uncomp_len}")
    return bytes(out)


def _iter_leveldb_log_records(data: bytes) -> List[bytes]:
    block_size = 32768
    n = len(data)
    out: List[bytes] = []
    frag = bytearray()
    in_frag = False
    for blk_start in range(0, n, block_size):
        blk = data[blk_start : blk_start + block_size]
        pos = 0
        blen = len(blk)
        while blen - pos >= 7:
            _, length, rtype = struct.unpack_from("<IHB", blk, pos)
            pos += 7
            if rtype == 0 and length == 0:
                in_frag = False
                frag.clear()
                break
            if pos + length > blen:
                in_frag = False
                frag.clear()
                break
            chunk = blk[pos : pos + length]
            pos += length
            if rtype == 1:
                in_frag = False
                frag.clear()
                out.append(chunk)
            elif rtype == 2:
                frag = bytearray(chunk)
                in_frag = True
            elif rtype == 3 and in_frag:
                frag.extend(chunk)
            elif rtype == 4 and in_frag:
                frag.extend(chunk)
                in_frag = False
                out.append(bytes(frag))
                frag.clear()
    return out


def _resolve_leveldb_active_files(leveldb_dir: Path) -> Optional[Tuple[Set[int], Set[int]]]:
    current_file = leveldb_dir / "CURRENT"
    if not current_file.is_file():
        return None
    try:
        manifest_name = current_file.read_text(encoding="utf-8", errors="ignore").strip()
        if not manifest_name or Path(manifest_name).name != manifest_name or not manifest_name.startswith("MANIFEST-"):
            return None
        manifest_path = leveldb_dir / manifest_name
        if not manifest_path.is_file():
            return None
        live_sst: Set[int] = set()
        log_num = 0
        prev_log_num = -1
        saw_edit = False
        for rec in _iter_leveldb_log_records(manifest_path.read_bytes()):
            p = 0
            end = len(rec)
            while p < end:
                try:
                    tag, p = _read_varint(rec, p, end)
                    if tag == 1:
                        slen, p = _read_varint(rec, p, end)
                        if p + slen > end:
                            break
                        p += slen
                    elif tag == 2:
                        log_num, p = _read_varint(rec, p, end)
                        saw_edit = True
                    elif tag in (3, 4):
                        _, p = _read_varint(rec, p, end)
                    elif tag == 5:
                        _, p = _read_varint(rec, p, end)
                        klen, p = _read_varint(rec, p, end)
                        if p + klen > end:
                            break
                        p += klen
                    elif tag == 6:
                        _, p = _read_varint(rec, p, end)
                        fnum, p = _read_varint(rec, p, end)
                        live_sst.discard(fnum)
                        saw_edit = True
                    elif tag == 7:
                        _, p = _read_varint(rec, p, end)
                        fnum, p = _read_varint(rec, p, end)
                        _, p = _read_varint(rec, p, end)
                        s_len, p = _read_varint(rec, p, end)
                        p += s_len
                        l_len, p = _read_varint(rec, p, end)
                        p += l_len
                        if p > end:
                            break
                        live_sst.add(fnum)
                        saw_edit = True
                    elif tag == 9:
                        prev_log_num, p = _read_varint(rec, p, end)
                    else:
                        break
                except ValueError:
                    break
        if not saw_edit:
            return None
        valid_logs = {log_num}
        if prev_log_num > 0:
            valid_logs.add(prev_log_num)
        return live_sst, valid_logs
    except Exception:
        return None


def _parse_sstable_block(raw_block: bytes) -> List[Tuple[bytes, bytes]]:
    blen = len(raw_block)
    if blen < 4:
        return []
    num_restarts = struct.unpack_from("<I", raw_block, blen - 4)[0]
    if num_restarts > (blen - 4) // 4:
        return []
    limit = blen - 4 * (1 + num_restarts)
    pos = 0
    prev_key = b""
    entries: List[Tuple[bytes, bytes]] = []
    append = entries.append
    while pos < limit:
        b0 = raw_block[pos]
        if b0 < 0x80:
            shared = b0
            pos += 1
        else:
            try:
                shared, pos = _read_varint(raw_block, pos, limit)
            except ValueError:
                break
        if pos >= limit:
            break
        b1 = raw_block[pos]
        if b1 < 0x80:
            non_shared = b1
            pos += 1
        else:
            try:
                non_shared, pos = _read_varint(raw_block, pos, limit)
            except ValueError:
                break
        if pos >= limit:
            break
        b2 = raw_block[pos]
        if b2 < 0x80:
            val_len = b2
            pos += 1
        else:
            try:
                val_len, pos = _read_varint(raw_block, pos, limit)
            except ValueError:
                break
        if shared > len(prev_key) or pos + non_shared + val_len > limit:
            break
        key = (prev_key[:shared] + raw_block[pos : pos + non_shared]) if shared else raw_block[pos : pos + non_shared]
        pos += non_shared
        val = raw_block[pos : pos + val_len]
        pos += val_len
        prev_key = key
        append((key, val))
    return entries


def _read_sstable_block(data: bytes, offset: int, size: int) -> bytes:
    if offset < 0 or size < 0 or offset + size + 5 > len(data):
        raise ValueError("Out-of-bounds SSTable block")
    payload = data[offset : offset + size]
    ctype = data[offset + size]
    if ctype == 0:
        return payload
    if ctype == 1:
        return snappy_decompress(payload)
    raise ValueError(f"Unsupported SSTable block compression type {ctype}")


def _sstable_block_overlaps_spans(
    prev_max_ukey: Optional[bytes],
    curr_max_ukey: bytes,
    spans: Sequence[Tuple[bytes, Optional[bytes]]],
) -> bool:
    for lo, hi in spans:
        if curr_max_ukey >= lo and (hi is None or prev_max_ukey is None or prev_max_ukey < hi):
            return True
    return False


def _iter_sstable_records(
    data: bytes,
    spans: Sequence[Tuple[bytes, bytes]],
) -> List[Tuple[int, int, bytes, bytes]]:
    if len(data) < 48 or data[-8:] != b"\x57\xfb\x80\x8b\x24\x75\x47\xdb":
        return []
    footer = data[-48:]
    try:
        _, p = _read_varint(footer, 0, 40)
        _, p = _read_varint(footer, p, 40)
        idx_off, p = _read_varint(footer, p, 40)
        idx_sz, _ = _read_varint(footer, p, 40)
        idx_block = _read_sstable_block(data, idx_off, idx_sz)
    except Exception:
        return []
    results: List[Tuple[int, int, bytes, bytes]] = []
    prev_max_ukey: Optional[bytes] = None
    for idx_ikey, handle_bytes in _parse_sstable_block(idx_block):
        curr_max_ukey = idx_ikey[:-8] if len(idx_ikey) >= 8 else idx_ikey
        should_read = _sstable_block_overlaps_spans(prev_max_ukey, curr_max_ukey, spans)
        prev_max_ukey = curr_max_ukey
        if not should_read:
            continue
        try:
            b_off, hp = _read_varint(handle_bytes, 0)
            b_sz, _ = _read_varint(handle_bytes, hp)
            d_block = _read_sstable_block(data, b_off, b_sz)
        except Exception:
            continue
        for ikey, val in _parse_sstable_block(d_block):
            if len(ikey) >= 8:
                ukey = ikey[:-8]
                tag = struct.unpack_from("<Q", ikey, len(ikey) - 8)[0]
                results.append(((tag >> 8), (tag & 0xFF), ukey, val))
    return results


def _iter_wal_records(data: bytes) -> List[Tuple[int, int, bytes, bytes]]:
    results: List[Tuple[int, int, bytes, bytes]] = []
    for rec in _iter_leveldb_log_records(data):
        if len(rec) < 12:
            continue
        base_seq, count = struct.unpack_from("<QI", rec, 0)
        rp = 12
        end = len(rec)
        for i in range(count):
            if rp >= end:
                break
            vtype = rec[rp]
            rp += 1
            try:
                klen, rp = _read_varint(rec, rp, end)
                if rp + klen > end:
                    break
                ukey = rec[rp : rp + klen]
                rp += klen
                if vtype == 1:
                    vlen, rp = _read_varint(rec, rp, end)
                    if rp + vlen > end:
                        break
                    val = rec[rp : rp + vlen]
                    rp += vlen
                elif vtype == 0:
                    val = b""
                else:
                    break
                results.append((base_seq + i, vtype, ukey, val))
            except ValueError:
                break
    return results


def decode_chromium_domstorage_string(raw: bytes) -> Optional[str]:
    if not raw:
        return None
    tag = raw[0]
    body = raw[1:]
    if tag == 1:
        return body.decode("latin-1")
    if tag == 0:
        if len(body) % 2 != 0:
            return None
        return body.decode("utf-16-le", errors="surrogatepass")
    return None


def canonicalize_web_origin(raw_origin: str) -> Optional[str]:
    """Validate and normalize first-party http/https web origins (rejecting partitioned `^` StorageKeys)."""
    if not raw_origin or "^" in raw_origin or "://" not in raw_origin:
        return None
    parsed = urllib.parse.urlsplit(raw_origin)
    scheme = (parsed.scheme or "").lower()
    host = (parsed.hostname or "").lower()
    if scheme not in ("http", "https") or not host:
        return None
    try:
        port = parsed.port
    except ValueError:
        return None
    host_fmt = f"[{host}]" if (":" in host and not host.startswith("[")) else host
    default_port = 443 if scheme == "https" else 80
    if port is not None and port != default_port:
        return f"{scheme}://{host_fmt}:{port}"
    return f"{scheme}://{host_fmt}"


_CACHE_LOCK = threading.RLock()
_LS_CACHE: Dict[Tuple[str, Tuple[Tuple[str, int, int], ...]], Tuple[Dict[str, Dict[str, str]], Dict[str, int]]] = {}


_DISCORD_WEB_HOSTS: Tuple[str, ...] = ("discord.com", "ptb.discord.com", "canary.discord.com")
_DISCORD_LDB_PREFIXES: Tuple[bytes, ...] = (
    b"_https://discord.com\x00",
    b"_https://ptb.discord.com\x00",
    b"_https://canary.discord.com\x00",
)
_DISCORD_ENGINE_BOUND_LS_KEYS: Set[str] = {
    "deviceProperties",
    "devicePropertiesVersion",
    "installation_id_v3",
    "gateway_encoding_override",
    "GatewayEncodingStore",
    "DerivedQosDataStore",
    "ApexExperimentStore",
    "UserSettingsProtoStore-Cache",
    "stylebot-cache",
    "ljs-hide",
}


def _sanitize_discord_cross_engine_ls(
    kv: Dict[str, str],
    target_engine: str,
    *,
    source_engine: Optional[str] = None,
) -> Dict[str, str]:
    """Strip engine-bound Discord super-properties, installation IDs, gateway encoding overrides,
    and libdiscore experiment/QoS caches when migrating across browser engines (e.g. Chromium -> Gecko
    or Gecko -> Chromium) while preserving authentication (`token`, `tokens`, `user_id_cache`,
    `MultiAccountStore`, `email_cache`) and user UI preferences."""
    if not kv:
        return kv
    if source_engine in ("chromium", "gecko"):
        is_cross_engine = source_engine != target_engine
    else:
        raw_dp = kv.get("deviceProperties") or ""
        is_cross_engine = True
        if raw_dp:
            low_dp = raw_dp.lower()
            if target_engine == "gecko" and '"firefox"' in low_dp:
                is_cross_engine = False
            elif target_engine == "chromium" and ('"chrome"' in low_dp or '"chromium"' in low_dp):
                is_cross_engine = False
    always_strip = {"gateway_encoding_override", "stylebot-cache", "ljs-hide"}
    keys_to_drop = _DISCORD_ENGINE_BOUND_LS_KEYS if is_cross_engine else always_strip
    if not any(k in kv for k in keys_to_drop):
        return kv
    return {k: v for k, v in kv.items() if k not in keys_to_drop}


_DISCORD_TOKEN_EPOCH_SEC = 1_293_840_000  # 2011-01-01T00:00:00Z


def _parse_discord_token_meta(token_str: Optional[str]) -> Tuple[Optional[str], Optional[int]]:
    """Decode non-secret `(user_id_snowflake, issued_unix_sec)` from a 3-part Discord user token."""
    if not token_str or not isinstance(token_str, str):
        return None, None
    clean = token_str.strip().strip('"')
    parts = clean.split(".")
    if len(parts) != 3:
        return None, None
    uid_out: Optional[str] = None
    issued_out: Optional[int] = None
    try:
        p0 = parts[0] + ("=" * ((4 - len(parts[0]) % 4) % 4))
        dec_uid = base64.urlsafe_b64decode(p0.encode("ascii")).decode("ascii")
        if dec_uid.isdigit() and 10 <= len(dec_uid) <= 24:
            uid_out = dec_uid
    except Exception:
        uid_out = None
    try:
        p1 = parts[1] + ("=" * ((4 - len(parts[1]) % 4) % 4))
        ts_bytes = base64.urlsafe_b64decode(p1.encode("ascii"))
        if 3 <= len(ts_bytes) <= 8:
            val = int.from_bytes(ts_bytes, "big")
            if 0 < val < _DISCORD_TOKEN_EPOCH_SEC:
                issued_out = val + _DISCORD_TOKEN_EPOCH_SEC
            elif _DISCORD_TOKEN_EPOCH_SEC <= val <= MAX_UNIX_SECONDS:
                issued_out = val
    except Exception:
        issued_out = None
    return uid_out, issued_out


def _extract_discord_activity_ts_ms(kv: Dict[str, str], fallback_origin_ts_us: int = 0) -> int:
    best_ms = 0
    raw_proto_ts = kv.get("UserSettingsProtoLastWriteTimes")
    if raw_proto_ts:
        try:
            pt = json.loads(raw_proto_ts)
            if isinstance(pt, dict):
                for v in pt.values():
                    if isinstance(v, (int, float)) and int(v) > best_ms:
                        best_ms = int(v)
        except Exception:
            pass
    raw_hb = kv.get("LAST_CLIENT_HEARTBEAT_SESSION")
    if raw_hb:
        try:
            hb = json.loads(raw_hb)
            if isinstance(hb, dict):
                for k in ("lastUsedTimestamp", "createdAtTimestamp"):
                    v = hb.get(k)
                    if isinstance(v, (int, float)) and int(v) > best_ms:
                        best_ms = int(v)
        except Exception:
            pass
    if best_ms <= 0 and fallback_origin_ts_us > 0:
        best_ms = int(fallback_origin_ts_us // 1000)
    return best_ms


def _extract_active_discord_user_id(kv: Dict[str, str]) -> Optional[str]:
    raw_uid = kv.get("user_id_cache")
    if not raw_uid:
        return None
    try:
        uid_val = json.loads(raw_uid)
    except Exception:
        uid_val = raw_uid.strip().strip('"')
    if not isinstance(uid_val, str) or not uid_val.strip() or uid_val.strip().lower() == "null":
        return None
    active_uid = uid_val.strip()
    raw_mas = kv.get("MultiAccountStore")
    if raw_mas:
        try:
            mas = json.loads(raw_mas)
            users = ((mas.get("_state") or {}).get("users")) if isinstance(mas, dict) else None
            if isinstance(users, list) and users:
                matched = [u for u in users if isinstance(u, dict) and str(u.get("id") or "") == active_uid]
                if matched and int(matched[0].get("tokenStatus", 2)) != 2:
                    return None
        except Exception:
            pass
    return active_uid


def _extract_valid_discord_token_str(kv: Dict[str, str], active_uid: Optional[str] = None) -> Optional[str]:
    raw_tok = kv.get("token")
    if raw_tok:
        try:
            t_val = json.loads(raw_tok)
        except Exception:
            t_val = None
        if isinstance(t_val, str) and len(t_val.strip()) >= 20:
            return t_val.strip()
    raw_toks = kv.get("tokens")
    if raw_toks and active_uid:
        try:
            t_map = json.loads(raw_toks)
            if isinstance(t_map, dict):
                cand = t_map.get(active_uid)
                if isinstance(cand, str) and len(cand.strip()) >= 20:
                    return cand.strip()
        except Exception:
            pass
    return None


def _extract_discord_effective_auth(
    kv: Dict[str, str],
) -> Tuple[Optional[str], Optional[str], Optional[int], bool]:
    """Return `(user_id, token_str, issued_sec, explicit_logged_out)` from a Discord LocalStorage snapshot."""
    if not kv:
        return None, None, None, False
    raw_uid = kv.get("user_id_cache")
    parsed_uid: Optional[str] = None
    if raw_uid:
        try:
            u_obj = json.loads(raw_uid)
        except Exception:
            u_obj = raw_uid.strip().strip('"')
        if isinstance(u_obj, str) and u_obj.strip() and u_obj.strip().lower() != "null":
            parsed_uid = u_obj.strip()

    explicit_logged_out = False
    raw_mas = kv.get("MultiAccountStore")
    if raw_mas:
        try:
            mas = json.loads(raw_mas)
            users = ((mas.get("_state") or {}).get("users")) if isinstance(mas, dict) else None
            if isinstance(users, list) and users:
                target_u = None
                if parsed_uid:
                    matched = [u for u in users if isinstance(u, dict) and str(u.get("id") or "") == parsed_uid]
                    if matched:
                        target_u = matched[0]
                elif len(users) == 1 and isinstance(users[0], dict):
                    target_u = users[0]
                if target_u is not None and int(target_u.get("tokenStatus", 2)) != 2:
                    explicit_logged_out = True
        except Exception:
            pass

    if explicit_logged_out:
        return parsed_uid, None, None, True

    tok = _extract_valid_discord_token_str(kv, parsed_uid)
    if not tok and kv.get("tokens"):
        try:
            t_map = json.loads(kv["tokens"])
            if isinstance(t_map, dict):
                real_entries = [
                    (str(k), str(v).strip())
                    for k, v in t_map.items()
                    if str(k) != "__analytics__" and isinstance(v, str) and len(v.strip()) >= 20
                ]
                if len(real_entries) == 1:
                    if not parsed_uid:
                        parsed_uid = real_entries[0][0]
                    tok = real_entries[0][1]
        except Exception:
            pass

    sf_uid, issued_sec = _parse_discord_token_meta(tok) if tok else (None, None)
    return (sf_uid or parsed_uid), tok, issued_sec, False


def _resolve_discord_local_storage_merge(
    inc_kv: Dict[str, str],
    dst_kv: Dict[str, str],
    *,
    src_ts_us: int = 0,
    dst_ts_us: int = 0,
) -> Tuple[Dict[str, str], bool]:
    """Protect a newer valid Discord session in `dst_kv` from being overwritten by an older unpurged
    or logged-out `inc_kv` even under `conflict_policy='overwrite'`.
    Returns `(resolved_inc_kv, keep_target_entirely)`."""
    if not dst_kv:
        return inc_kv, False
    dst_uid, dst_tok, dst_issued, dst_logged_out = _extract_discord_effective_auth(dst_kv)
    if dst_logged_out or not dst_tok:
        return inc_kv, False

    inc_uid, inc_tok, inc_issued, inc_logged_out = _extract_discord_effective_auth(inc_kv)
    if inc_logged_out:
        return dst_kv, True
    if not inc_tok:
        if inc_uid and dst_uid and inc_uid == dst_uid:
            merged = dict(inc_kv)
            merged["token"] = json.dumps(dst_tok)
            if "tokens" in dst_kv and merged.get("tokens") in (None, "", "{}"):
                merged["tokens"] = dst_kv["tokens"]
            if "MultiAccountStore" in dst_kv and "MultiAccountStore" not in merged:
                merged["MultiAccountStore"] = dst_kv["MultiAccountStore"]
            return merged, False
        return dst_kv, True

    if inc_tok == dst_tok:
        return inc_kv, False

    if inc_issued is not None and dst_issued is not None and inc_issued != dst_issued:
        if dst_issued > inc_issued:
            return dst_kv, True
        return inc_kv, False

    inc_act_ms = _extract_discord_activity_ts_ms(inc_kv, src_ts_us)
    dst_act_ms = _extract_discord_activity_ts_ms(dst_kv, dst_ts_us)
    if dst_act_ms > 0 and (inc_act_ms <= 0 or dst_act_ms > inc_act_ms):
        return dst_kv, True
    return inc_kv, False


def read_arc_profile_local_storage(
    profile_dir: Path,
    *,
    use_cache: bool = True,
) -> Tuple[Dict[str, Dict[str, str]], Dict[str, int]]:
    """
    Snapshot & parse Chromium's `Local Storage/leveldb` directory without touching LOCK or Keychain.
    Returns `(origin_kv_map, origin_last_modified_us)`.
    """
    leveldb_dir = profile_dir / "Local Storage" / "leveldb"
    if not leveldb_dir.is_dir():
        return {}, {}

    sig_items: List[Tuple[str, int, int]] = []
    try:
        for entry in sorted(leveldb_dir.iterdir(), key=lambda p: p.name):
            if entry.is_file() and entry.name != "LOCK":
                st = entry.stat()
                sig_items.append((entry.name, int(st.st_size), int(st.st_mtime_ns)))
    except OSError:
        return {}, {}

    cache_key = (str(leveldb_dir), tuple(sig_items))
    if use_cache:
        with _CACHE_LOCK:
            cached_ls = _LS_CACHE.get(cache_key)
        if cached_ls is not None:
            return cached_ls

    active_info = _resolve_leveldb_active_files(leveldb_dir)
    spans = ((b"META:", b"META;"), (b"_http://", b"_http:/0"), (b"_https://", b"_https:/0"))
    best: Dict[bytes, Tuple[int, int, bytes]] = {}
    discord_best_put: Dict[bytes, Tuple[int, bytes]] = {}

    try:
        dir_names = sorted(os.listdir(leveldb_dir))
    except OSError:
        return {}, {}

    for fn in dir_names:
        if fn == "LOCK":
            continue
        fp = leveldb_dir / fn
        if fn.endswith((".ldb", ".sst")):
            stem = fn.rsplit(".", 1)[0]
            if active_info is not None and stem.isdigit() and int(stem) not in active_info[0]:
                continue
            try:
                raw_bytes = fp.read_bytes()
            except OSError:
                continue
            records = _iter_sstable_records(raw_bytes, spans)
        elif fn.endswith(".log"):
            stem = fn.rsplit(".", 1)[0]
            if active_info is not None and stem.isdigit():
                fnum = int(stem)
                min_log = min(active_info[1]) if active_info[1] else 0
                if fnum < min_log and fnum not in active_info[1]:
                    continue
            try:
                raw_bytes = fp.read_bytes()
            except OSError:
                continue
            records = _iter_wal_records(raw_bytes)
        else:
            continue

        for seq, vtype, ukey, val in records:
            if not (ukey.startswith(b"_http") or ukey.startswith(b"META:http")):
                continue
            prev = best.get(ukey)
            if prev is None or (seq, vtype) >= (prev[0], prev[1]):
                best[ukey] = (seq, vtype, val)
            if vtype == 1 and ukey.startswith(_DISCORD_LDB_PREFIXES):
                prev_put = discord_best_put.get(ukey)
                if prev_put is None or seq >= prev_put[0]:
                    discord_best_put[ukey] = (seq, val)

    origin_items: Dict[str, Dict[str, str]] = {}
    origin_ts_us: Dict[str, int] = {}

    for ukey, (_, vtype, val) in best.items():
        if vtype != 1:
            continue
        if ukey.startswith(b"META:"):
            raw_orig = ukey[5:].decode("utf-8", errors="ignore").strip()
            norm_orig = canonicalize_web_origin(raw_orig)
            if norm_orig and val:
                try:
                    p = 0
                    while p < len(val):
                        ftag, p = _read_varint(val, p)
                        wtype = ftag & 0x07
                        fno = ftag >> 3
                        if wtype == 0:
                            fval, p = _read_varint(val, p)
                            if fno == 1 and fval > CHROMIUM_EPOCH_OFFSET_US:
                                origin_ts_us[norm_orig] = int(fval - CHROMIUM_EPOCH_OFFSET_US)
                        elif wtype == 1:
                            p += 8
                        elif wtype == 2:
                            sl, p = _read_varint(val, p)
                            p += sl
                        elif wtype == 5:
                            p += 4
                        else:
                            break
                except Exception:
                    pass
            continue

        nul = ukey.find(b"\x00", 1)
        if nul <= 1:
            continue
        raw_orig = ukey[1:nul].decode("utf-8", errors="ignore").strip()
        norm_orig = canonicalize_web_origin(raw_orig)
        if not norm_orig:
            continue
        k_str = decode_chromium_domstorage_string(ukey[nul + 1 :])
        v_str = decode_chromium_domstorage_string(val)
        if k_str is None or v_str is None:
            continue
        origin_items.setdefault(norm_orig, {})[k_str] = v_str

    # Recover Discord active-tab `hideToken()` tombstoned `token` / `tokens` when `user_id_cache` & `MultiAccountStore` confirm active login
    if discord_best_put:
        for d_host in _DISCORD_WEB_HOSTS:
            d_orig = f"https://{d_host}"
            d_kv = origin_items.get(d_orig)
            if not d_kv:
                continue
            act_uid = _extract_active_discord_user_id(d_kv)
            if not act_uid or _extract_valid_discord_token_str(d_kv, act_uid):
                continue
            d_pfx = f"_https://{d_host}\x00".encode("utf-8")
            hist_kv: Dict[str, str] = {}
            for h_uk, (_, h_val) in discord_best_put.items():
                if not h_uk.startswith(d_pfx):
                    continue
                hk = decode_chromium_domstorage_string(h_uk[len(d_pfx) :])
                if hk in ("token", "tokens"):
                    hv = decode_chromium_domstorage_string(h_val)
                    if hv is not None:
                        hist_kv[hk] = hv
            if "tokens" in hist_kv and "tokens" not in d_kv:
                try:
                    tm = json.loads(hist_kv["tokens"])
                    if isinstance(tm, dict) and isinstance(tm.get(act_uid), str) and len(tm[act_uid].strip()) >= 20:
                        d_kv["tokens"] = hist_kv["tokens"]
                        d_kv["token"] = json.dumps(tm[act_uid].strip())
                except Exception:
                    pass
            if "token" not in d_kv and "token" in hist_kv:
                try:
                    tv = json.loads(hist_kv["token"])
                    if isinstance(tv, str) and len(tv.strip()) >= 20:
                        d_kv["token"] = json.dumps(tv.strip())
                except Exception:
                    pass

    origin_items = {orig: kv for orig, kv in origin_items.items() if kv}
    result = (origin_items, origin_ts_us)
    if use_cache:
        with _CACHE_LOCK:
            if len(_LS_CACHE) >= 64:
                _LS_CACHE.clear()
            _LS_CACHE[cache_key] = result
    return result


def utf16_code_unit_len(text: str) -> int:
    return len(text.encode("utf-16-le", errors="surrogatepass")) // 2


def encode_gecko_lsng_value(val_str: str) -> Tuple[int, int, int, bytes]:
    u16_len = utf16_code_unit_len(val_str)
    try:
        utf8_bytes = val_str.encode("utf-8")
        return u16_len, 1, 0, utf8_bytes
    except UnicodeEncodeError:
        u16_bytes = val_str.encode("utf-16-le", errors="surrogatepass")
        return len(u16_bytes) // 2, 0, 0, u16_bytes


def sanitize_gecko_origin_dir(origin_no_suffix: str, suffix: str = "") -> str:
    return GECKO_QUOTA_REPLACE_CHARS_RE.sub("+", origin_no_suffix) + suffix


def build_gecko_origin_spec(raw_origin: str, user_context_id: int) -> Optional[GeckoOriginSpec]:
    canon = canonicalize_web_origin(raw_origin)
    if not canon:
        return None
    parsed = urllib.parse.urlsplit(canon)
    raw_host = (parsed.hostname or "").lower()
    if not raw_host:
        return None
    if ":" in raw_host and not raw_host.startswith("["):
        base_group = f"[{raw_host}]"
    else:
        base_group = compute_base_domain(raw_host)
    if not base_group:
        return None
    suffix = f"^userContextId={user_context_id}" if user_context_id > 0 else ""
    group = base_group + suffix
    full_origin = canon + suffix
    dir_name = sanitize_gecko_origin_dir(canon, suffix)
    return GeckoOriginSpec(
        canonical_origin=canon,
        full_origin=full_origin,
        suffix=suffix,
        group=group,
        dir_name=dir_name,
    )


def build_gecko_metadata_v2(*, timestamp_us: int, suffix: str, group: str, full_origin: str) -> bytes:
    suf_b = suffix.encode("utf-8")
    grp_b = group.encode("utf-8")
    ori_b = full_origin.encode("utf-8")
    maint_days = max(0, int(timestamp_us // 1_000_000 // 86400))
    return (
        struct.pack(">qBII", timestamp_us, 0, 3, maint_days)
        + struct.pack(">I", len(suf_b)) + suf_b
        + struct.pack(">I", len(grp_b)) + grp_b
        + struct.pack(">I", len(ori_b)) + ori_b
        + b"\x00"
    )


def strip_gecko_metadata_v2_usage_trailer(raw_mv2: bytes) -> bytes:
    if len(raw_mv2) < 30:
        return raw_mv2
    try:
        pos = 17
        slen = struct.unpack_from(">I", raw_mv2, pos)[0]; pos += 4 + slen
        glen = struct.unpack_from(">I", raw_mv2, pos)[0]; pos += 4 + glen
        olen = struct.unpack_from(">I", raw_mv2, pos)[0]; pos += 4 + olen
        pos += 1
        if pos <= len(raw_mv2):
            return raw_mv2[:pos]
    except Exception:
        pass
    return raw_mv2


def _ensure_gecko_lsng_db_initialized(conn: sqlite3.Connection, full_origin: str, now_us: int) -> None:
    cur = conn.cursor()
    cur.execute("SELECT name FROM sqlite_master WHERE type='table' AND name='data'")
    if cur.fetchone() is None:
        conn.executescript(
            """
            PRAGMA page_size = 1024;
            PRAGMA auto_vacuum = 2;
            PRAGMA journal_mode = DELETE;
            PRAGMA user_version = 80;
            CREATE TABLE database(
                origin TEXT NOT NULL,
                usage INTEGER NOT NULL DEFAULT 0,
                last_vacuum_time INTEGER NOT NULL DEFAULT 0,
                last_analyze_time INTEGER NOT NULL DEFAULT 0,
                last_vacuum_size INTEGER NOT NULL DEFAULT 0
            );
            CREATE TABLE data(
                key TEXT PRIMARY KEY,
                utf16_length INTEGER NOT NULL,
                conversion_type INTEGER NOT NULL,
                compression_type INTEGER NOT NULL,
                last_access_time INTEGER NOT NULL DEFAULT 0,
                value BLOB NOT NULL
            );
            """
        )
        conn.execute(
            "INSERT INTO database (origin, usage, last_vacuum_time, last_analyze_time, last_vacuum_size) VALUES (?, 0, ?, 0, 0)",
            (full_origin, now_us),
        )
        conn.commit()


def apply_local_storage_to_zen(
    zen_profile: ZenProfileInfo,
    ls_batches: Sequence[Tuple[List[Tuple[GeckoOriginSpec, Dict[str, str], int]], ProfileImportStats]],
    *,
    conflict_policy: str = "overwrite",
    source_engine: Optional[str] = None,
    now_us: int,
    dry_run: bool = False,
) -> Set[str]:
    wrote_any_origin = False
    written_dir_names: List[str] = []
    preserved_discord_bds: Set[str] = set()
    written_zen_ls_ts: Dict[str, int] = {}
    default_storage_root = zen_profile.path / "storage" / "default"

    for origin_entries, stats in ls_batches:
        for spec, kv_items, arc_origin_ts_us in origin_entries:
            if not kv_items:
                continue
            origin_dir = default_storage_root / spec.dir_name
            ls_dir = origin_dir / "ls"
            ls_db = ls_dir / "data.sqlite"
            mv2_path = origin_dir / ".metadata-v2"

            existing_keys: Set[str] = set()
            zen_origin_ts_us = 0
            if mv2_path.is_file():
                try:
                    raw_mv2 = mv2_path.read_bytes()
                    if len(raw_mv2) >= 8:
                        zen_origin_ts_us = int(struct.unpack_from(">q", raw_mv2, 0)[0])
                except Exception:
                    zen_origin_ts_us = 0
            orig_host = (urllib.parse.urlsplit(spec.canonical_origin).hostname or "").lower()
            existing_discord_auth: Dict[str, str] = {}
            if ls_db.is_file():
                try:
                    with SQLiteSnapshot(ls_db, prefix="arc2zen-lsro-") as snap_ls:
                        ro_conn = SQLiteSnapshot.connect_readonly(snap_ls)
                        try:
                            existing_keys = {str(r[0]) for r in ro_conn.execute("SELECT key FROM data").fetchall()}
                            if orig_host in _DISCORD_WEB_HOSTS:
                                cols_d = {r[1] for r in ro_conn.execute("PRAGMA table_info(data)").fetchall()}
                                c_conv = "conversion_type" if "conversion_type" in cols_d else "1"
                                c_comp = "compression_type" if "compression_type" in cols_d else "0"
                                for dk, dconv, dcomp, dblob in ro_conn.execute(
                                    f"SELECT key, {c_conv}, {c_comp}, value FROM data WHERE key IN ('token', 'tokens', 'user_id_cache', 'MultiAccountStore', 'email_cache', 'LAST_CLIENT_HEARTBEAT_SESSION', 'UserSettingsProtoLastWriteTimes')"
                                ).fetchall():
                                    try:
                                        rb = bytes(dblob) if dblob is not None else b""
                                        comp_i = int(dcomp or 0)
                                        if comp_i not in (0, 1):
                                            continue
                                        if comp_i == 1 and rb:
                                            rb = snappy_decompress(rb)
                                        if int(dconv if dconv is not None else 1) == 0:
                                            dv = rb.decode("utf-16-le", errors="surrogatepass")
                                        else:
                                            dv = rb.decode("utf-8", errors="replace")
                                        existing_discord_auth[str(dk)] = dv
                                    except Exception:
                                        continue
                        finally:
                            ro_conn.close()
                except Exception:
                    existing_keys = set()

            if orig_host in _DISCORD_WEB_HOSTS and existing_discord_auth:
                kv_items, keep_dst_discord = _resolve_discord_local_storage_merge(
                    kv_items,
                    existing_discord_auth,
                    src_ts_us=arc_origin_ts_us,
                    dst_ts_us=zen_origin_ts_us,
                )
                if keep_dst_discord:
                    bd_keep = compute_base_domain(orig_host)
                    if bd_keep:
                        preserved_discord_bds.add(bd_keep)
                    stats.ls_keys_skipped += len(kv_items)
                    continue
                if conflict_policy == "newer" and existing_keys and arc_origin_ts_us > 0 and zen_origin_ts_us > arc_origin_ts_us:
                    _, dst_tok_chk, _, dst_out_chk = _extract_discord_effective_auth(existing_discord_auth)
                    _, inc_tok_chk, _, _ = _extract_discord_effective_auth(kv_items)
                    if dst_tok_chk and not dst_out_chk and inc_tok_chk == dst_tok_chk:
                        stats.ls_keys_skipped += len(kv_items)
                        continue
            elif (
                conflict_policy == "newer"
                and spec.dir_name not in written_zen_ls_ts
                and existing_keys
                and arc_origin_ts_us > 0
                and zen_origin_ts_us > arc_origin_ts_us
            ):
                stats.ls_keys_skipped += len(kv_items)
                continue

            prev_run_ts = written_zen_ls_ts.get(spec.dir_name)
            atomic_replace = (conflict_policy in ("overwrite", "newer")) and (prev_run_ts is None)
            if orig_host in _DISCORD_WEB_HOSTS:
                kv_items = _sanitize_discord_cross_engine_ls(kv_items, "gecko", source_engine=source_engine)
            added = 0
            updated = 0
            skipped = 0
            rows_to_write: List[Tuple[str, int, int, int, int, bytes]] = []

            for k, v in kv_items.items():
                if len(k) > 524288 or len(v) > 8 * 1024 * 1024:
                    continue
                u16_len, conv, comp, blob = encode_gecko_lsng_value(v)
                if k in existing_keys:
                    if conflict_policy == "skip" or (
                        conflict_policy == "newer" and prev_run_ts is not None and arc_origin_ts_us > 0 and prev_run_ts > arc_origin_ts_us
                    ):
                        skipped += 1
                        continue
                    updated += 1
                else:
                    added += 1
                rows_to_write.append((k, u16_len, conv, comp, 0, blob))

            stats.ls_keys_added += added
            stats.ls_keys_updated += updated
            stats.ls_keys_skipped += skipped
            if added > 0 or updated > 0:
                stats.ls_origins_written += 1
                bd = compute_base_domain(orig_host)
                if bd:
                    stats.domain_counts[bd] = stats.domain_counts.get(bd, 0) + added + updated

            if dry_run or not rows_to_write:
                continue

            ls_dir.mkdir(parents=True, exist_ok=True)
            if mv2_path.is_file():
                cleaned_mv2 = strip_gecko_metadata_v2_usage_trailer(mv2_path.read_bytes())
                tmp_mv2 = origin_dir / ".metadata-v2.tmp"
                tmp_mv2.write_bytes(cleaned_mv2)
                os.replace(tmp_mv2, mv2_path)
            else:
                mv2_bytes = build_gecko_metadata_v2(
                    timestamp_us=now_us,
                    suffix=spec.suffix,
                    group=spec.group,
                    full_origin=spec.full_origin,
                )
                tmp_mv2 = origin_dir / ".metadata-v2.tmp"
                tmp_mv2.write_bytes(mv2_bytes)
                os.replace(tmp_mv2, mv2_path)

            conn = sqlite3.connect(str(ls_db), timeout=15.0)
            try:
                _ensure_gecko_lsng_db_initialized(conn, spec.full_origin, now_us)
                cur = conn.cursor()
                if atomic_replace:
                    cur.execute("DELETE FROM data")
                cur.executemany(
                    """
                    INSERT INTO data (key, utf16_length, conversion_type, compression_type, last_access_time, value)
                    VALUES (?, ?, ?, ?, ?, ?)
                    ON CONFLICT(key) DO UPDATE SET
                        utf16_length = excluded.utf16_length,
                        conversion_type = excluded.conversion_type,
                        compression_type = excluded.compression_type,
                        last_access_time = excluded.last_access_time,
                        value = excluded.value
                    """,
                    rows_to_write,
                )
                total_usage = 0
                for r_key, r_u16_len in cur.execute("SELECT key, utf16_length FROM data").fetchall():
                    total_usage += utf16_code_unit_len(str(r_key)) + int(r_u16_len or 0)
                cur.execute("SELECT COUNT(*) FROM database")
                if cur.fetchone()[0] == 0:
                    cur.execute(
                        "INSERT INTO database (origin, usage, last_vacuum_time, last_analyze_time, last_vacuum_size) VALUES (?, ?, ?, 0, 0)",
                        (spec.full_origin, total_usage, now_us),
                    )
                else:
                    cur.execute("UPDATE database SET origin = ?, usage = ?", (spec.full_origin, total_usage))
                conn.commit()
                qc = conn.execute("PRAGMA quick_check").fetchone()
                if not qc or str(qc[0]).lower() != "ok":
                    raise MigrationError(f"写入后 Zen Local Storage 库自检失败 ({spec.dir_name})", "verify_failed")
            finally:
                conn.close()

            for stale_sidecar in ("-wal", "-shm", "-journal"):
                Path(str(ls_db) + stale_sidecar).unlink(missing_ok=True)
            (ls_dir / "usage-journal").unlink(missing_ok=True)
            usage_file = ls_dir / "usage"
            tmp_usage = ls_dir / f".usage.tmp-{os.getpid()}"
            tmp_usage.write_bytes(b"\x42\x0a\x42\x0a" + struct.pack(">q", max(0, int(total_usage))))
            if os.name != "nt":
                tmp_usage.chmod(0o600)
            os.replace(tmp_usage, usage_file)
            if os.name != "nt" and ls_db.is_file():
                ls_db.chmod(0o600)

            if atomic_replace and orig_host in _DISCORD_WEB_HOSTS:
                disc_cache_dir = origin_dir / "cache"
                if disc_cache_dir.is_dir():
                    shutil.rmtree(disc_cache_dir, ignore_errors=True)
                disc_idb_dir = origin_dir / "idb"
                if disc_idb_dir.is_dir():
                    shutil.rmtree(disc_idb_dir, ignore_errors=True)

            if atomic_replace and orig_host == "web.telegram.org":
                tg_idb_dir = origin_dir / "idb"
                if tg_idb_dir.is_dir():
                    cleaned_cnt = 0
                    for child in list(tg_idb_dir.iterdir()):
                        try:
                            if child.is_dir():
                                shutil.rmtree(child)
                            else:
                                child.unlink(missing_ok=True)
                            cleaned_cnt += 1
                        except OSError:
                            pass
                    if cleaned_cnt > 0:
                        stats.telegram_idb_cleaned += 1

            wrote_any_origin = True
            written_dir_names.append(spec.dir_name)
            written_zen_ls_ts[spec.dir_name] = max(prev_run_ts or 0, arc_origin_ts_us)

    if wrote_any_origin and not dry_run:
        _sync_zen_storage_sqlite_origins(zen_profile, written_dir_names, now_us=now_us)
    return preserved_discord_bds


# ---------------------------------------------------------------------------
# Pure-Python Snappy Compressor, Chromium IndexedDB V8 Reader & Gecko IDB Writer
# ---------------------------------------------------------------------------
_FIREBASE_IDB_CACHE: Dict[Tuple[str, Tuple[Tuple[str, int, int], ...]], Tuple[Dict[str, Dict[str, Any]], Dict[str, int]]] = {}

SCTAG_FLOAT_MAX = 0xFFF00000
SCTAG_HEADER = 0xFFF10000
SCTAG_NULL = 0xFFFF0000
SCTAG_UNDEFINED = 0xFFFF0001
SCTAG_BOOLEAN = 0xFFFF0002
SCTAG_INT32 = 0xFFFF0003
SCTAG_STRING = 0xFFFF0004
SCTAG_ARRAY_OBJECT = 0xFFFF0007
SCTAG_OBJECT_OBJECT = 0xFFFF0008
SCTAG_END_OF_KEYS = 0xFFFF0013
JS_STRUCTURED_CLONE_VERSION = 9
JS_SC_DIFFERENT_PROCESS_FOR_IDB = 3
GECKO_IDB_DEFAULT_SCHEMA_VERSION = 432


def _encode_varint(val: int) -> bytes:
    if val < 0:
        raise ValueError("varint must be non-negative")
    out = bytearray()
    while val >= 0x80:
        out.append((val & 0x7F) | 0x80)
        val >>= 7
    out.append(val & 0x7F)
    return bytes(out)


def snappy_compress(data: bytes) -> bytes:
    n = len(data)
    out = bytearray(_encode_varint(n))
    if n == 0:
        return bytes(out)

    def _emit_literal(lit: bytes) -> None:
        ln = len(lit)
        if ln == 0:
            return
        m1 = ln - 1
        if m1 < 60:
            out.append(m1 << 2)
        elif m1 <= 0xFF:
            out.append(60 << 2)
            out.append(m1)
        elif m1 <= 0xFFFF:
            out.append(61 << 2)
            out.extend(struct.pack("<H", m1))
        elif m1 <= 0xFFFFFF:
            out.append(62 << 2)
            out.extend(struct.pack("<I", m1)[:3])
        else:
            out.append(63 << 2)
            out.extend(struct.pack("<I", m1))
        out.extend(lit)

    def _emit_copy(offset: int, length: int) -> None:
        while length > 0:
            chunk = min(length, 64)
            if 0 < length - chunk < 4:
                chunk = length - 4
            if 4 <= chunk <= 11 and offset < 2048:
                out.append(0x01 | ((chunk - 4) << 2) | ((offset >> 8) << 5))
                out.append(offset & 0xFF)
            elif offset < 65536:
                out.append(0x02 | ((chunk - 1) << 2))
                out.extend(struct.pack("<H", offset))
            else:
                out.append(0x03 | ((chunk - 1) << 2))
                out.extend(struct.pack("<I", offset))
            length -= chunk

    if n < 16:
        _emit_literal(data)
        return bytes(out)

    table: Dict[int, int] = {}
    lit_start = 0
    ip = 0
    limit = n - 4
    while ip <= limit:
        w = struct.unpack_from("<I", data, ip)[0]
        h = ((w * 0x1E35A7BD) & 0xFFFFFFFF) >> 18
        cand = table.get(h, -1)
        table[h] = ip
        if cand >= 0 and 0 < ip - cand <= 65535 and data[cand : cand + 4] == data[ip : ip + 4]:
            _emit_literal(data[lit_start:ip])
            offset = ip - cand
            mlen = 4
            while ip + mlen < n and data[cand + mlen] == data[ip + mlen]:
                mlen += 1
            _emit_copy(offset, mlen)
            ip += mlen
            lit_start = ip
        else:
            ip += 1
    _emit_literal(data[lit_start:])
    return bytes(out)


def gecko_idb_sqlite_filename(dbname: str) -> str:
    h = 0
    raw16 = dbname.encode("utf-16-le", "surrogatepass")
    for i in range(0, len(raw16), 2):
        code = raw16[i] | (raw16[i + 1] << 8)
        h = ((h << 5) | (h >> 27)) & 0xFFFFFFFF
        h = ((h ^ code) * 0x9E3779B9) & 0xFFFFFFFF
    enc: List[str] = []
    for ch in dbname:
        o = ord(ch)
        if ch in '/:*?"<>|\\%' or o < 0x20 or o > 0x7E:
            for b in ch.encode("utf-8", "surrogatepass"):
                enc.append(f"%{b:02X}")
        else:
            enc.append(ch)
    s = "".join(enc)
    out: List[str] = []
    lo, hi = 0, len(s) - 1
    while lo <= hi and len(out) < 21:
        out.append(s[lo])
        lo += 1
        if lo <= hi and len(out) < 21:
            out.append(s[hi])
            hi -= 1
    return f"{h}{''.join(out)}.sqlite"


def encode_gecko_idb_key(key: str) -> bytes:
    buf = bytearray([0x30])
    u16 = key.encode("utf-16-le", "surrogatepass")
    for i in range(0, len(u16), 2):
        val = u16[i] | (u16[i + 1] << 8)
        if val <= 0x007E:
            buf.append(val + 1)
        elif val <= 0x407E:
            c = (val - 0x7F + 0x8000) & 0xFFFF
            buf.append((c >> 8) & 0xFF)
            buf.append(c & 0xFF)
        else:
            c = ((val << 6) | 0x00C00000) & 0xFFFFFF
            buf.append((c >> 16) & 0xFF)
            buf.append((c >> 8) & 0xFF)
            buf.append(c & 0xFF)
    while buf and buf[-1] == 0:
        buf.pop()
    return bytes(buf)


def encode_spidermonkey_structured_clone(val: Any) -> bytes:
    import math

    buf = bytearray()

    def _pair(tag: int, data: int) -> None:
        buf.extend(struct.pack("<II", data & 0xFFFFFFFF, tag & 0xFFFFFFFF))

    def _write_str(s: str) -> None:
        try:
            raw_l1 = s.encode("latin-1")
            is_l1 = True
        except UnicodeEncodeError:
            is_l1 = False
        if is_l1:
            ln = len(raw_l1)
            _pair(SCTAG_STRING, 0x80000000 | ln)
            buf.extend(raw_l1)
            pad = (-ln) & 7
            if pad:
                buf.extend(b"\x00" * pad)
        else:
            raw_u16 = s.encode("utf-16-le", "surrogatepass")
            units = len(raw_u16) // 2
            _pair(SCTAG_STRING, units)
            buf.extend(raw_u16)
            pad = (-len(raw_u16)) & 7
            if pad:
                buf.extend(b"\x00" * pad)

    def _write_double(f: float) -> None:
        if math.isnan(f):
            buf.extend(struct.pack("<II", 0x00000000, 0x7FF80000))
        else:
            raw_d = struct.pack("<d", f)
            _, hi = struct.unpack("<II", raw_d)
            if hi > SCTAG_FLOAT_MAX and not math.isinf(f):
                buf.extend(struct.pack("<II", 0x00000000, 0x7FF80000))
            else:
                buf.extend(raw_d)

    active_sc_ids: Set[int] = set()

    def _enc(v: Any, depth: int = 0) -> None:
        if depth > 128:
            raise ValueError("Exceeded maximum StructuredClone nesting depth")
        if v is None:
            _pair(SCTAG_NULL, 0)
        elif v is True:
            _pair(SCTAG_BOOLEAN, 1)
        elif v is False:
            _pair(SCTAG_BOOLEAN, 0)
        elif isinstance(v, int):
            if -2147483648 <= v <= 2147483647:
                _pair(SCTAG_INT32, v & 0xFFFFFFFF)
            else:
                _write_double(float(v))
        elif isinstance(v, float):
            _write_double(v)
        elif isinstance(v, str):
            _write_str(v)
        elif isinstance(v, (bytes, bytearray)):
            raw_ab = bytes(v)
            _pair(0xFFFF0009, len(raw_ab))
            buf.extend(raw_ab)
            pad_ab = (-len(raw_ab)) & 7
            if pad_ab:
                buf.extend(b"\x00" * pad_ab)
        elif isinstance(v, (list, tuple)):
            oid = id(v)
            if oid in active_sc_ids:
                raise ValueError("Cyclic structure in StructuredClone encoder")
            active_sc_ids.add(oid)
            try:
                _pair(SCTAG_ARRAY_OBJECT, len(v))
                for idx, item in enumerate(v):
                    _pair(SCTAG_INT32, idx)
                    _enc(item, depth + 1)
                _pair(SCTAG_END_OF_KEYS, 0)
            finally:
                active_sc_ids.discard(oid)
        elif isinstance(v, dict):
            oid = id(v)
            if oid in active_sc_ids:
                raise ValueError("Cyclic structure in StructuredClone encoder")
            active_sc_ids.add(oid)
            try:
                _pair(SCTAG_OBJECT_OBJECT, 0)
                for k, item in v.items():
                    _write_str(str(k))
                    _enc(item, depth + 1)
                _pair(SCTAG_END_OF_KEYS, 0)
            finally:
                active_sc_ids.discard(oid)
        else:
            _write_str(str(v))

    _pair(SCTAG_HEADER, (JS_STRUCTURED_CLONE_VERSION << 16) | JS_SC_DIFFERENT_PROCESS_FOR_IDB)
    _enc(val)
    return bytes(buf)


class _V8UndefinedSentinel:
    pass


_V8_UNDEF = _V8UndefinedSentinel()


def _iter_all_sstable_records_unfiltered(raw: bytes):
    if len(raw) < 48:
        return
    footer = raw[-48:]
    if footer[40:] != b"\x57\xfb\x80\x8b\x24\x75\x47\xdb":
        return
    try:
        p = 0
        _, p = _read_varint(footer, p, 40)
        _, p = _read_varint(footer, p, 40)
        idx_off, p = _read_varint(footer, p, 40)
        idx_sz, p = _read_varint(footer, p, 40)
        idx_blk = _read_sstable_block(raw, idx_off, idx_sz)
        if not idx_blk:
            return
        idx_entries = list(_parse_sstable_block(idx_blk))
    except Exception:
        return
    for _, h_bytes in idx_entries:
        try:
            hp = 0
            b_off, hp = _read_varint(h_bytes, hp, len(h_bytes))
            b_sz, hp = _read_varint(h_bytes, hp, len(h_bytes))
            dblk = _read_sstable_block(raw, b_off, b_sz)
            if dblk:
                block_rows = list(_parse_sstable_block(dblk))
            else:
                block_rows = []
        except Exception:
            continue
        for item_kv in block_rows:
            yield item_kv


def _dump_idb_leveldb_live_records(ldb_dir: Path) -> Dict[bytes, bytes]:
    active = _resolve_leveldb_active_files(ldb_dir)
    sst_nums = active[0] if active else set()
    log_nums = active[1] if active else set()
    entries: List[Tuple[int, int, bytes, bytes]] = []
    files: List[Tuple[str, int, Path]] = []
    for f in sorted(ldb_dir.iterdir()):
        if not f.is_file():
            continue
        if f.suffix in (".ldb", ".sst") and f.stem.isdigit():
            num = int(f.stem)
            if not active or num in sst_nums:
                files.append(("ldb", num, f))
        elif f.suffix == ".log" and f.stem.isdigit():
            num = int(f.stem)
            min_log_idb = min(log_nums) if log_nums else 0
            if not active or num >= min_log_idb or num in log_nums:
                files.append(("log", num, f))

    for ftype, _, fp in files:
        try:
            raw = fp.read_bytes()
        except OSError:
            continue
        if ftype == "ldb":
            for ikey, val in _iter_all_sstable_records_unfiltered(raw):
                if len(ikey) >= 8:
                    ukey = ikey[:-8]
                    seq_type = struct.unpack_from("<Q", ikey, len(ikey) - 8)[0]
                    entries.append((seq_type >> 8, seq_type & 0xFF, ukey, val))
        else:
            entries.extend(_iter_wal_records(raw))

    entries.sort(key=lambda x: (x[0], x[1]))
    live: Dict[bytes, bytes] = {}
    for _, vtype, ukey, val in entries:
        if vtype == 1:
            live[ukey] = val
        elif vtype == 0:
            live.pop(ukey, None)
    return live


def _decode_idb_key_prefix(buf: bytes, pos: int = 0) -> Tuple[int, int, int, int]:
    if pos >= len(buf):
        raise ValueError("Empty IDB KeyPrefix")
    b0 = buf[pos]
    pos += 1
    db_len = ((b0 >> 5) & 0x07) + 1
    st_len = ((b0 >> 2) & 0x07) + 1
    ix_len = (b0 & 0x03) + 1
    if pos + db_len + st_len + ix_len > len(buf):
        raise ValueError("Truncated IDB KeyPrefix")
    db_id = int.from_bytes(buf[pos : pos + db_len], "little")
    pos += db_len
    st_id = int.from_bytes(buf[pos : pos + st_len], "little")
    pos += st_len
    ix_id = int.from_bytes(buf[pos : pos + ix_len], "little")
    pos += ix_len
    return db_id, st_id, ix_id, pos


def _read_idb_utf16be_with_len(buf: bytes, pos: int) -> Tuple[str, int]:
    units, pos = _read_varint(buf, pos, len(buf))
    blen = units * 2
    if pos + blen > len(buf):
        raise ValueError("Truncated IDB StringWithLength")
    return buf[pos : pos + blen].decode("utf-16-be", errors="surrogatepass"), pos + blen


def decode_blink_v8_serialized_value(
    raw_leveldb_val: bytes,
    *,
    database_id: int = 0,
    blob_entry_bytes: Optional[bytes] = None,
    blob_root: Optional[Path] = None,
    strip_record_version: bool = True,
) -> Any:
    n = len(raw_leveldb_val)
    pos = 0
    if strip_record_version and pos < n and not (raw_leveldb_val[pos] == 0xFF and pos + 1 < n and 0x09 <= raw_leveldb_val[pos + 1] <= 0x20):
        _, pos = _read_varint(raw_leveldb_val, pos, n)
    payload = raw_leveldb_val[pos:]

    if len(payload) >= 4 and payload[0] == 0xFF and payload[1] == 0x11 and payload[2] == 0x01:
        if not blob_entry_bytes or blob_root is None:
            raise ValueError("External IndexedDB blob required but missing")
        _, bp = _read_varint(payload, 3, len(payload))
        blob_idx, _ = _read_varint(payload, bp, len(payload))
        ep = 0
        ext_blob_nums: List[int] = []
        while ep < len(blob_entry_bytes):
            otype = blob_entry_bytes[ep]
            ep += 1
            if otype in (0, 1):
                bnum, ep = _read_varint(blob_entry_bytes, ep, len(blob_entry_bytes))
                _, ep = _read_idb_utf16be_with_len(blob_entry_bytes, ep)
                _, ep = _read_varint(blob_entry_bytes, ep, len(blob_entry_bytes))
                if otype == 1:
                    _, ep = _read_idb_utf16be_with_len(blob_entry_bytes, ep)
                    _, ep = _read_varint(blob_entry_bytes, ep, len(blob_entry_bytes))
                ext_blob_nums.append(bnum)
            elif otype == 2:
                tlen, ep = _read_varint(blob_entry_bytes, ep, len(blob_entry_bytes))
                ep += tlen
                ext_blob_nums.append(-1)
            else:
                break
        if blob_idx >= len(ext_blob_nums) or ext_blob_nums[blob_idx] < 0:
            raise ValueError("Invalid external blob index")
        bnum = ext_blob_nums[blob_idx]
        bpath = blob_root / f"{database_id:x}" / f"{(bnum >> 8) & 0xFF:02x}" / f"{bnum:x}"
        payload = bpath.read_bytes()

    if len(payload) >= 4 and payload[0] == 0xFF and payload[1] == 0x11 and payload[2] == 0x02:
        decomp = snappy_decompress(payload[3:])
        if decomp is None:
            raise ValueError("Failed to Snappy-decompress IndexedDB value")
        payload = decomp

    raw = payload
    n = len(raw)
    pos = 0
    v8_ver = 15
    if pos < n and raw[pos] == 0xFF:
        pos += 1
        blink_ver, pos = _read_varint(raw, pos, n)
        if blink_ver < 16:
            v8_ver = blink_ver
        else:
            if blink_ver >= 21 and pos < n and raw[pos] == 0xFE:
                if pos + 13 > n:
                    raise ValueError("Truncated Blink v21 trailer header")
                trailer_off = struct.unpack_from(">Q", raw, pos + 1)[0]
                pos += 13
                if 0 < trailer_off <= n:
                    n = trailer_off
            while pos < n and raw[pos] == 0x00:
                pos += 1
            if pos < n and raw[pos] == 0xFF:
                pos += 1
                v8_ver, pos = _read_varint(raw, pos, n)

    refs: List[Any] = []

    def _zigzag(p: int) -> Tuple[int, int]:
        u, p = _read_varint(raw, p, n)
        return (u >> 1) ^ -(u & 1), p

    def _parse(p: int, depth: int = 0) -> Tuple[Any, int]:
        if depth > 128:
            raise ValueError("Exceeded maximum V8 nesting depth")
        while p < n and raw[p] == 0x00:
            p += 1
        if p >= n:
            raise ValueError("Unexpected EOF in V8 stream")
        tag = raw[p]
        p += 1
        if tag == ord("?"):
            _, p = _read_varint(raw, p, n)
            return _parse(p, depth + 1)
        if tag in (ord("_"), ord("-")):
            return _V8_UNDEF, p
        if tag == ord("0"):
            return None, p
        if tag == ord("T"):
            return True, p
        if tag == ord("F"):
            return False, p
        if tag == ord("I"):
            return _zigzag(p)
        if tag == ord("U"):
            return _read_varint(raw, p, n)
        if tag == ord("N"):
            if p + 8 > n:
                raise ValueError("Truncated V8 double")
            return struct.unpack_from("<d", raw, p)[0], p + 8
        if tag == ord("Z"):
            bf, p = _read_varint(raw, p, n)
            bl = bf >> 1
            if p + bl > n:
                raise ValueError("Truncated V8 BigInt")
            mag = int.from_bytes(raw[p : p + bl], "little")
            return (-mag if (bf & 1) else mag), p + bl
        if tag == ord('"'):
            slen, p = _read_varint(raw, p, n)
            if p + slen > n:
                raise ValueError("Truncated V8 string")
            return raw[p : p + slen].decode("latin-1"), p + slen
        if tag == ord("S"):
            slen, p = _read_varint(raw, p, n)
            if p + slen > n:
                raise ValueError("Truncated V8 string")
            return raw[p : p + slen].decode("utf-8", errors="surrogatepass"), p + slen
        if tag == ord("c"):
            blen, p = _read_varint(raw, p, n)
            if p + blen > n:
                raise ValueError("Truncated V8 UTF-16 string")
            return raw[p : p + blen].decode("utf-16-le", errors="surrogatepass"), p + blen
        if tag == ord("^"):
            rid, p = _read_varint(raw, p, n)
            if rid < 0 or rid >= len(refs):
                raise ValueError("Invalid V8 backreference")
            return refs[rid], p
        if tag == ord("D"):
            if p + 8 > n:
                raise ValueError("Truncated V8 Date")
            ms = struct.unpack_from("<d", raw, p)[0]
            refs.append(ms)
            return ms, p + 8
        if tag == ord("y"):
            refs.append(True)
            return True, p
        if tag == ord("x"):
            refs.append(False)
            return False, p
        if tag == ord("n"):
            if p + 8 > n:
                raise ValueError("Truncated V8 Number")
            dv = struct.unpack_from("<d", raw, p)[0]
            refs.append(dv)
            return dv, p + 8
        if tag == ord("s"):
            if p < n and raw[p] in (ord('"'), ord("S"), ord("c")):
                sv, p = _parse(p, depth + 1)
                sv_s = str(sv)
                refs.append(sv_s)
                return sv_s, p
            slen, p = _read_varint(raw, p, n)
            if p + slen > n:
                raise ValueError("Truncated V8 StringObject")
            sv = raw[p : p + slen].decode("utf-8", errors="surrogatepass")
            refs.append(sv)
            return sv, p + slen
        if tag == ord("B"):
            blen, p = _read_varint(raw, p, n)
            if p + blen > n:
                raise ValueError("Truncated V8 ArrayBuffer")
            ab = raw[p : p + blen]
            p += blen
            refs.append(ab)
            q = p
            while q < n and raw[q] == 0x00:
                q += 1
            if q < n and raw[q] == ord("V"):
                p = q + 1
                _, p = _read_varint(raw, p, n)
                boff, p = _read_varint(raw, p, n)
                vlen, p = _read_varint(raw, p, n)
                if v8_ver >= 14:
                    _, p = _read_varint(raw, p, n)
                if boff < 0 or vlen < 0 or boff + vlen > len(ab):
                    raise ValueError("Out-of-bounds V8 ArrayBufferView")
                view = list(ab[boff : boff + vlen])
                refs.append(view)
                return view, p
            return list(ab), p
        if tag == ord("o"):
            obj: Dict[str, Any] = {}
            refs.append(obj)
            while True:
                while p < n and raw[p] == 0x00:
                    p += 1
                if p >= n:
                    raise ValueError("Truncated V8 Object")
                if raw[p] == ord("{"):
                    p += 1
                    _, p = _read_varint(raw, p, n)
                    return obj, p
                k, p = _parse(p, depth + 1)
                v, p = _parse(p, depth + 1)
                if v is not _V8_UNDEF:
                    obj[str(k)] = v
        if tag == ord("A"):
            length, p = _read_varint(raw, p, n)
            arr: List[Any] = []
            refs.append(arr)
            for _ in range(length):
                item, p = _parse(p, depth + 1)
                arr.append(None if item is _V8_UNDEF else item)
            while True:
                while p < n and raw[p] == 0x00:
                    p += 1
                if p >= n:
                    raise ValueError("Truncated V8 Array")
                if raw[p] == ord("$"):
                    p += 1
                    _, p = _read_varint(raw, p, n)
                    _, p = _read_varint(raw, p, n)
                    return arr, p
                _, p = _parse(p, depth + 1)
                _, p = _parse(p, depth + 1)
        if tag == ord("a"):
            length, p = _read_varint(raw, p, n)
            sarr: Any = [None] * min(length, 65536) if length <= 65536 else {}
            refs.append(sarr)
            while True:
                while p < n and raw[p] == 0x00:
                    p += 1
                if p >= n:
                    raise ValueError("Truncated V8 SparseArray")
                if raw[p] == ord("@"):
                    p += 1
                    _, p = _read_varint(raw, p, n)
                    _, p = _read_varint(raw, p, n)
                    return sarr, p
                k, p = _parse(p, depth + 1)
                v, p = _parse(p, depth + 1)
                if v is not _V8_UNDEF:
                    if isinstance(sarr, list) and isinstance(k, int) and 0 <= k < len(sarr):
                        sarr[k] = v
                    elif isinstance(sarr, dict):
                        sarr[str(k)] = v
        if tag == ord(";"):
            mp: Dict[str, Any] = {}
            refs.append(mp)
            while True:
                while p < n and raw[p] == 0x00:
                    p += 1
                if p >= n:
                    raise ValueError("Truncated V8 Map")
                if raw[p] == ord(":"):
                    p += 1
                    _, p = _read_varint(raw, p, n)
                    return mp, p
                mk, p = _parse(p, depth + 1)
                mv, p = _parse(p, depth + 1)
                mp[str(mk)] = mv
        if tag == ord("'"):
            st_list: List[Any] = []
            refs.append(st_list)
            while True:
                while p < n and raw[p] == 0x00:
                    p += 1
                if p >= n:
                    raise ValueError("Truncated V8 Set")
                if raw[p] == ord(","):
                    p += 1
                    _, p = _read_varint(raw, p, n)
                    return st_list, p
                sv, p = _parse(p, depth + 1)
                st_list.append(sv)
        raise ValueError(f"Unsupported V8 tag 0x{tag:02x}")

    val, _ = _parse(pos)
    return val


def read_arc_profile_firebase_auth(
    profile_dir: Path,
    use_cache: bool = True,
) -> Tuple[Dict[str, Dict[str, Dict[str, Any]]], Dict[str, int]]:
    idb_root = profile_dir / "IndexedDB"
    if not idb_root.is_dir() or idb_root.is_symlink():
        return {}, {}

    idb_sig: List[Tuple[str, int, int]] = []
    try:
        for child_d in sorted(idb_root.iterdir(), key=lambda x: x.name):
            if not child_d.is_dir() or child_d.is_symlink() or not child_d.name.endswith(".indexeddb.leveldb"):
                continue
            c_max_mt = 0
            c_tot_sz = 0
            for c_fp in child_d.iterdir():
                if c_fp.is_file() and c_fp.suffix in (".ldb", ".sst", ".log"):
                    st_c = c_fp.stat()
                    c_max_mt = max(c_max_mt, int(st_c.st_mtime_ns))
                    c_tot_sz += int(st_c.st_size)
            idb_sig.append((child_d.name, c_max_mt, c_tot_sz))
    except OSError:
        pass
    cache_key = (str(idb_root), tuple(idb_sig))
    if use_cache:
        with _CACHE_LOCK:
            cached_fb = _FIREBASE_IDB_CACHE.get(cache_key)
        if cached_fb is not None:
            return cached_fb

    needle_ascii = b"firebaselocalstorage"
    needle_u16be = b"\x00f\x00i\x00r\x00e\x00b\x00a\x00s\x00e\x00l\x00o\x00c\x00a\x00l\x00s\x00t\x00o\x00r\x00a\x00g\x00e"
    needle_u16le = b"f\x00i\x00r\x00e\x00b\x00a\x00s\x00e\x00l\x00o\x00c\x00a\x00l\x00s\x00t\x00o\x00r\x00a\x00g\x00e\x00"

    fb_by_origin: Dict[str, Dict[str, Dict[str, Any]]] = {}
    fb_ts_by_origin: Dict[str, int] = {}

    for ldb_dir in sorted(idb_root.iterdir(), key=lambda x: x.name):
        if not ldb_dir.is_dir() or ldb_dir.is_symlink() or not ldb_dir.name.endswith(".indexeddb.leveldb"):
            continue
        m_dir = re.match(r"^(https?)_(.+)_(\d+)\.indexeddb\.leveldb$", ldb_dir.name)
        if not m_dir:
            continue
        scheme, host_part, port_str = m_dir.groups()
        port_num = int(port_str)
        url_host = f"[{host_part}]" if (":" in host_part and not host_part.startswith("[")) else host_part
        if port_num == 0 or (scheme == "https" and port_num == 443) or (scheme == "http" and port_num == 80):
            orig_url = f"{scheme}://{url_host}"
        else:
            orig_url = f"{scheme}://{url_host}:{port_num}"

        has_marker = False
        max_mtime = 0.0
        for fp in ldb_dir.iterdir():
            if not fp.is_file() or fp.suffix not in (".ldb", ".sst", ".log"):
                continue
            try:
                st_f = fp.stat()
                if st_f.st_mtime > max_mtime:
                    max_mtime = st_f.st_mtime
                if not has_marker and 0 < st_f.st_size <= 16 * 1024 * 1024:
                    low = fp.read_bytes().lower()
                    if needle_ascii in low or needle_u16be in low or needle_u16le in low:
                        has_marker = True
            except OSError:
                continue
        if not has_marker:
            continue

        with tempfile.TemporaryDirectory(prefix="arc2zen-idbsnap-") as tmp_str:
            tmp_dir = Path(tmp_str)
            for item in ldb_dir.iterdir():
                if item.is_file() and not item.is_symlink() and item.name != "LOCK":
                    try:
                        shutil.copy2(item, tmp_dir / item.name)
                    except OSError:
                        pass
            live = _dump_idb_leveldb_live_records(tmp_dir)

        fb_db_ids: Set[int] = set()
        store_ids_by_db: Dict[int, Set[int]] = {}
        data_rows: List[Tuple[int, int, bytes, str, bytes]] = []
        blob_entries: Dict[Tuple[int, int, bytes], bytes] = {}

        for ukey, uval in live.items():
            try:
                db_id, st_id, ix_id, p = _decode_idb_key_prefix(ukey, 0)
            except ValueError:
                continue
            if db_id == 0 and st_id == 0 and ix_id == 0:
                if p < len(ukey) and ukey[p] == 0xC9:
                    try:
                        _, p2 = _read_idb_utf16be_with_len(ukey, p + 1)
                        db_name, _ = _read_idb_utf16be_with_len(ukey, p2)
                        if db_name == "firebaseLocalStorageDb" and uval:
                            fb_db_ids.add(int.from_bytes(uval, "little"))
                    except Exception:
                        continue
            elif st_id == 0 and ix_id == 0:
                if p < len(ukey) and ukey[p] == 0x32:
                    try:
                        s_id, p2 = _read_varint(ukey, p + 1, len(ukey))
                        if p2 < len(ukey) and ukey[p2] == 0x00:
                            s_name = uval.decode("utf-16-be", errors="surrogatepass")
                            if s_name == "firebaseLocalStorage":
                                store_ids_by_db.setdefault(db_id, set()).add(s_id)
                    except Exception:
                        continue
            elif ix_id == 1:
                if p < len(ukey) and ukey[p] == 0x01:
                    try:
                        idb_k_str, _ = _read_idb_utf16be_with_len(ukey, p + 1)
                        data_rows.append((db_id, st_id, ukey[p:], idb_k_str, uval))
                    except Exception:
                        continue
            elif ix_id == 3:
                blob_entries[(db_id, st_id, ukey[p:])] = uval

        if not fb_db_ids:
            continue

        blob_root = idb_root / f"{ldb_dir.stem[:-8]}.blob" if ldb_dir.name.endswith(".indexeddb.leveldb") else None
        records: Dict[str, Dict[str, Any]] = {}
        for db_id, st_id, raw_k_tail, k_str, raw_v in data_rows:
            if db_id not in fb_db_ids:
                continue
            valid_stores = store_ids_by_db.get(db_id)
            if valid_stores is not None and st_id not in valid_stores:
                continue
            try:
                decoded = decode_blink_v8_serialized_value(
                    raw_v,
                    database_id=db_id,
                    blob_entry_bytes=blob_entries.get((db_id, st_id, raw_k_tail)),
                    blob_root=blob_root,
                    strip_record_version=True,
                )
            except Exception:
                continue
            if isinstance(decoded, dict) and "value" in decoded:
                fk = str(decoded.get("fbase_key") or k_str)
                if fk.startswith("firebase:authUser:") or fk.startswith("firebase:"):
                    records[fk] = {"fbase_key": fk, "value": decoded["value"]}

        if any(k.startswith("firebase:authUser:") for k in records):
            fb_by_origin[orig_url] = records
            fb_ts_by_origin[orig_url] = int(max_mtime * 1_000_000) if max_mtime > 0 else int(time.time() * 1_000_000)

    if use_cache:
        with _CACHE_LOCK:
            if len(_FIREBASE_IDB_CACHE) >= 32:
                _FIREBASE_IDB_CACHE.clear()
            _FIREBASE_IDB_CACHE[cache_key] = (fb_by_origin, fb_ts_by_origin)
    return fb_by_origin, fb_ts_by_origin


def _detect_zen_idb_user_version(zen_profile: ZenProfileInfo) -> int:
    default_root = zen_profile.path / "storage" / "default"
    if default_root.is_dir():
        for sq in sorted(default_root.glob("*/idb/*.sqlite"))[:8]:
            try:
                with SQLiteSnapshot(sq, prefix="arc2zen-idbver-") as snap:
                    conn = SQLiteSnapshot.connect_readonly(snap)
                    try:
                        row = conn.execute("PRAGMA user_version").fetchone()
                        if row and int(row[0] or 0) >= 400:
                            return int(row[0])
                    finally:
                        conn.close()
            except Exception:
                continue
    return GECKO_IDB_DEFAULT_SCHEMA_VERSION


def _ensure_gecko_origin_metadata_v2(origin_dir: Path, spec: GeckoOriginSpec, now_us: int) -> None:
    origin_dir.mkdir(parents=True, exist_ok=True)
    mv2_path = origin_dir / ".metadata-v2"
    if mv2_path.is_file():
        cleaned = strip_gecko_metadata_v2_usage_trailer(mv2_path.read_bytes())
        tmp = origin_dir / ".metadata-v2.tmp"
        tmp.write_bytes(cleaned)
        os.replace(tmp, mv2_path)
    else:
        mv2_bytes = build_gecko_metadata_v2(
            timestamp_us=now_us,
            suffix=spec.suffix,
            group=spec.group,
            full_origin=spec.full_origin,
        )
        tmp = origin_dir / ".metadata-v2.tmp"
        tmp.write_bytes(mv2_bytes)
        os.replace(tmp, mv2_path)


def _extract_full_origin_from_gecko_origin_dir(origin_dir: Path) -> str:
    mv2 = origin_dir / ".metadata-v2"
    if mv2.is_file():
        try:
            raw = mv2.read_bytes()
            # Layout: [8B ts][1B persisted][4B r1][4B r2][4B sfx_len][sfx][4B grp_len][grp][4B orig_len][orig]
            pos = 17
            for idx in range(3):
                if pos + 4 > len(raw):
                    break
                slen = struct.unpack_from(">I", raw, pos)[0]
                pos += 4
                if pos + slen > len(raw):
                    break
                seg = raw[pos : pos + slen]
                pos += slen
                if idx == 2:
                    dec = seg.decode("utf-8", errors="ignore").strip()
                    if dec:
                        return dec
        except Exception:
            pass
    dname = origin_dir.name
    if "+++" in dname:
        scheme, _, rest = dname.partition("+++")
        host_part, sep, attr_part = rest.partition("^")
        if host_part.startswith("[") and "]" in host_part:
            rb = host_part.index("]")
            h_clean = host_part[: rb + 1].replace("+", ":")
            p_rest = host_part[rb + 1 :]
            if p_rest.startswith("+") and p_rest[1:].isdigit():
                host_fmt = f"{h_clean}:{p_rest[1:]}"
            else:
                host_fmt = h_clean
        else:
            hp = host_part.split("+", 1)
            host_fmt = f"{hp[0]}:{hp[1]}" if len(hp) == 2 and hp[1].isdigit() else hp[0]
        return f"{scheme}://{host_fmt}{sep}{attr_part}" if sep else f"{scheme}://{host_fmt}"
    return dname


def _sync_zen_storage_sqlite_origins(
    zen_profile: ZenProfileInfo,
    touched_dir_names: Sequence[str],
    *,
    now_us: Optional[int] = None,
) -> bool:
    """Update existing origin usage rows inside `storage.sqlite` in-place while keeping `cache.valid = 1`
    (avoiding Bugzilla 1567863's ~30s `QuotaManager::InitializeRepository` cold-boot lock across 500+
    origin directories that stalls Discord `fastConnect` `localStorage` & `libdiscore` `CacheStorage`).
    Falls back to `UPDATE cache SET valid = 0` ONLY when a brand-new origin directory not yet tracked
    in `storage.sqlite`'s `origin` table was created."""
    storage_db = zen_profile.path / "storage.sqlite"
    if not storage_db.is_file():
        return False
    default_root = zen_profile.path / "storage" / "default"
    sconn = sqlite3.connect(str(storage_db), timeout=10.0)
    try:
        scur = sconn.cursor()
        tables = {str(r[0]) for r in scur.execute("SELECT name FROM sqlite_master WHERE type='table'").fetchall()}
        if "cache" not in tables:
            return False
        if "origin" not in tables or "repository" not in tables or not touched_dir_names:
            scur.execute("UPDATE cache SET valid = 0 WHERE valid != 0")
            sconn.commit()
            try:
                sconn.execute("PRAGMA wal_checkpoint(TRUNCATE)")
            except sqlite3.Error:
                pass
            return False

        repo_row = scur.execute("SELECT id FROM repository WHERE name = 'default' LIMIT 1").fetchone()
        if repo_row is None:
            scur.execute("UPDATE cache SET valid = 0 WHERE valid != 0")
            sconn.commit()
            try:
                sconn.execute("PRAGMA wal_checkpoint(TRUNCATE)")
            except sqlite3.Error:
                pass
            return False

        def_repo_id = int(repo_row[0])
        orig_cols = {str(r[1]) for r in scur.execute("PRAGMA table_info(origin)").fetchall()}
        if not {"repository_id", "origin", "client_usages", "usage"}.issubset(orig_cols):
            scur.execute("UPDATE cache SET valid = 0 WHERE valid != 0")
            sconn.commit()
            try:
                sconn.execute("PRAGMA wal_checkpoint(TRUNCATE)")
            except sqlite3.Error:
                pass
            return False

        existing_origins: Dict[str, str] = {
            str(r[0]): str(r[1] or "")
            for r in scur.execute(
                "SELECT origin, client_usages FROM origin WHERE repository_id = ?",
                (def_repo_id,),
            ).fetchall()
        }

        needs_full_rescan = False
        eff_now_us = int(now_us if now_us is not None else time.time() * 1_000_000)
        for dname in dict.fromkeys(touched_dir_names):
            if not dname:
                continue
            odir = default_root / dname
            if not odir.is_dir():
                continue
            full_origin = _extract_full_origin_from_gecko_origin_dir(odir)
            if full_origin not in existing_origins:
                needs_full_rescan = True
                continue

            old_cu = existing_origins[full_origin]
            cu_order: List[str] = []
            cu_map: Dict[str, int] = {}
            for tok in old_cu.split():
                if len(tok) >= 2 and tok[0].isalpha() and tok[1:].isdigit():
                    if tok[0] not in cu_map:
                        cu_order.append(tok[0])
                    cu_map[tok[0]] = int(tok[1:])

            if not (odir / "cache").is_dir():
                cu_map.pop("C", None)

            ls_db = odir / "ls" / "data.sqlite"
            if ls_db.is_file():
                ls_usage = 0
                try:
                    lconn = sqlite3.connect(str(ls_db), timeout=5.0)
                    try:
                        urow = lconn.execute("SELECT usage FROM database LIMIT 1").fetchone()
                        if urow is not None and urow[0] is not None:
                            ls_usage = max(0, int(urow[0]))
                    finally:
                        lconn.close()
                except Exception:
                    ls_usage = 0
                if ls_usage <= 0:
                    try:
                        ls_usage = max(0, int(ls_db.stat().st_size))
                    except OSError:
                        ls_usage = 0
                if "L" not in cu_order:
                    cu_order.append("L")
                cu_map["L"] = ls_usage
            else:
                cu_map.pop("L", None)

            idb_dir = odir / "idb"
            if idb_dir.is_dir():
                idb_sz = 0
                for sub_p in idb_dir.rglob("*"):
                    if sub_p.is_file() and not sub_p.name.endswith(("-wal", "-shm", "-journal")):
                        try:
                            idb_sz += int(sub_p.stat().st_size)
                        except OSError:
                            pass
                if idb_sz > 0:
                    if "I" not in cu_order:
                        cu_order.insert(0, "I")
                    cu_map["I"] = idb_sz
                else:
                    cu_map.pop("I", None)
            else:
                cu_map.pop("I", None)

            std_order = [k for k in ("I", "C", "F", "L") if k in cu_map and cu_map[k] > 0]
            extra_order = [k for k in cu_order if k not in ("I", "C", "F", "L") and k in cu_map and cu_map[k] > 0]
            new_cu = " ".join(f"{k}{cu_map[k]}" for k in (*std_order, *extra_order))
            new_total = sum(v for v in cu_map.values() if v > 0)
            if "last_access_time" in orig_cols:
                scur.execute(
                    "UPDATE origin SET client_usages = ?, usage = ?, last_access_time = ? WHERE repository_id = ? AND origin = ?",
                    (new_cu, new_total, eff_now_us, def_repo_id, full_origin),
                )
            else:
                scur.execute(
                    "UPDATE origin SET client_usages = ?, usage = ? WHERE repository_id = ? AND origin = ?",
                    (new_cu, new_total, def_repo_id, full_origin),
                )

        if needs_full_rescan:
            scur.execute("UPDATE cache SET valid = 0 WHERE valid != 0")
        sconn.commit()
        try:
            sconn.execute("PRAGMA wal_checkpoint(TRUNCATE)")
        except sqlite3.Error:
            pass
        return not needs_full_rescan
    finally:
        sconn.close()


def _invalidate_zen_storage_sqlite_cache(
    zen_profile: ZenProfileInfo,
    touched_dir_names: Sequence[str] = (),
    *,
    now_us: Optional[int] = None,
) -> None:
    _sync_zen_storage_sqlite_origins(zen_profile, touched_dir_names, now_us=now_us)


def apply_firebase_idb_to_zen(
    zen_profile: ZenProfileInfo,
    fb_batches: Sequence[Tuple[List[Tuple[GeckoOriginSpec, Dict[str, Dict[str, Any]], int]], ProfileImportStats]],
    *,
    conflict_policy: str = "overwrite",
    now_us: int,
    dry_run: bool = False,
) -> None:
    idb_schema_ver = _detect_zen_idb_user_version(zen_profile)
    default_root = zen_profile.path / "storage" / "default"
    sq_name = gecko_idb_sqlite_filename("firebaseLocalStorageDb")
    files_dir_name = Path(sq_name).stem + ".files"
    wrote_any = False
    fb_written_dirs: List[str] = []
    pre_zen_fb_state: Dict[str, Tuple[bool, int]] = {}
    accum_zen_fb: Dict[str, Dict[str, Tuple[int, Dict[str, Any]]]] = {}

    for entries, stats in fb_batches:
        for spec, records, arc_ts_us in entries:
            if not records:
                continue
            origin_dir = default_root / spec.dir_name
            idb_dir = origin_dir / "idb"
            sq_path = idb_dir / sq_name
            mv2_path = origin_dir / ".metadata-v2"

            if spec.dir_name not in pre_zen_fb_state:
                z_ts = 0
                existed_sq = sq_path.is_file()
                if existed_sq:
                    for idb_cand in (sq_path, Path(str(sq_path) + "-wal")):
                        try:
                            if idb_cand.is_file():
                                z_ts = max(z_ts, int(idb_cand.stat().st_mtime * 1_000_000))
                        except OSError:
                            pass
                elif mv2_path.is_file():
                    try:
                        raw_mv2 = mv2_path.read_bytes()
                        if len(raw_mv2) >= 8:
                            z_ts = int(struct.unpack_from(">q", raw_mv2, 0)[0])
                    except Exception:
                        z_ts = 0
                pre_zen_fb_state[spec.dir_name] = (existed_sq, z_ts)
            pre_existed_sq, zen_ts_us = pre_zen_fb_state[spec.dir_name]

            if pre_existed_sq:
                if conflict_policy == "skip":
                    continue
                if conflict_policy == "newer" and arc_ts_us > 0 and zen_ts_us > arc_ts_us:
                    continue

            cur_acc = accum_zen_fb.setdefault(spec.dir_name, {})
            for fk_in, robj_in in records.items():
                prev_rec = cur_acc.get(fk_in)
                if prev_rec is None:
                    cur_acc[fk_in] = (arc_ts_us, robj_in)
                elif conflict_policy == "overwrite" or (conflict_policy == "newer" and arc_ts_us >= prev_rec[0]):
                    cur_acc[fk_in] = (arc_ts_us, robj_in)
            eff_records = {fk_k: rv_t[1] for fk_k, rv_t in cur_acc.items()}

            encoded_rows: List[Tuple[int, bytes, bytes]] = []
            for fk, rec_obj in sorted(eff_records.items()):
                k_blob = encode_gecko_idb_key(fk)
                sc_raw = encode_spidermonkey_structured_clone(rec_obj)
                sc_snappy = snappy_compress(sc_raw)
                encoded_rows.append((1, k_blob, sc_snappy))

            stats.idb_origins_written += 1
            stats.idb_records_written += len(encoded_rows)
            bd = compute_base_domain(urllib.parse.urlsplit(spec.canonical_origin).hostname or "")
            if bd:
                stats.domain_counts[bd] = stats.domain_counts.get(bd, 0) + len(encoded_rows)

            if dry_run:
                continue

            _ensure_gecko_origin_metadata_v2(origin_dir, spec, now_us)
            idb_dir.mkdir(parents=True, exist_ok=True)
            (idb_dir / files_dir_name).mkdir(parents=True, exist_ok=True)
            if os.name != "nt":
                for d_ch in (origin_dir, idb_dir, idb_dir / files_dir_name):
                    try:
                        d_ch.chmod(0o700)
                    except OSError:
                        pass

            tmp_sq = idb_dir / f".{sq_path.name}.tmp-{os.getpid()}"
            for ext in ("", "-wal", "-shm", "-journal"):
                Path(str(tmp_sq) + ext).unlink(missing_ok=True)

            conn = sqlite3.connect(str(tmp_sq), timeout=15.0)
            try:
                conn.create_function("update_refcount", 2, lambda a, b: None)
                conn.executescript(
                    f"""
                    PRAGMA page_size = 4096;
                    PRAGMA auto_vacuum = 2;
                    PRAGMA journal_mode = WAL;
                    PRAGMA user_version = {idb_schema_ver};
                    CREATE TABLE database(
                        name TEXT PRIMARY KEY,
                        origin TEXT NOT NULL,
                        version INTEGER NOT NULL DEFAULT 0,
                        last_vacuum_time INTEGER NOT NULL DEFAULT 0,
                        last_analyze_time INTEGER NOT NULL DEFAULT 0,
                        last_vacuum_size INTEGER NOT NULL DEFAULT 0
                    ) WITHOUT ROWID;
                    CREATE TABLE object_store(
                        id INTEGER PRIMARY KEY,
                        auto_increment INTEGER NOT NULL DEFAULT 0,
                        name TEXT NOT NULL,
                        key_path TEXT
                    );
                    CREATE TABLE object_store_index(
                        id INTEGER PRIMARY KEY,
                        object_store_id INTEGER NOT NULL,
                        name TEXT NOT NULL,
                        key_path TEXT NOT NULL,
                        unique_index INTEGER NOT NULL,
                        multientry INTEGER NOT NULL,
                        locale TEXT,
                        is_auto_locale BOOLEAN NOT NULL,
                        FOREIGN KEY (object_store_id) REFERENCES object_store(id)
                    );
                    CREATE TABLE object_data(
                        object_store_id INTEGER NOT NULL,
                        key BLOB NOT NULL,
                        index_data_values BLOB DEFAULT NULL,
                        file_ids TEXT,
                        data BLOB NOT NULL,
                        PRIMARY KEY (object_store_id, key),
                        FOREIGN KEY (object_store_id) REFERENCES object_store(id)
                    ) WITHOUT ROWID;
                    CREATE TABLE index_data(
                        index_id INTEGER NOT NULL,
                        value BLOB NOT NULL,
                        object_data_key BLOB NOT NULL,
                        object_store_id INTEGER NOT NULL,
                        value_locale BLOB,
                        PRIMARY KEY (index_id, value, object_data_key),
                        FOREIGN KEY (index_id) REFERENCES object_store_index(id),
                        FOREIGN KEY (object_store_id, object_data_key) REFERENCES object_data(object_store_id, key)
                    ) WITHOUT ROWID;
                    CREATE INDEX index_data_value_locale_index
                        ON index_data (index_id, value_locale, object_data_key, value)
                        WHERE value_locale IS NOT NULL;
                    CREATE TABLE unique_index_data(
                        index_id INTEGER NOT NULL,
                        value BLOB NOT NULL,
                        object_store_id INTEGER NOT NULL,
                        object_data_key BLOB NOT NULL,
                        value_locale BLOB,
                        PRIMARY KEY (index_id, value),
                        FOREIGN KEY (index_id) REFERENCES object_store_index(id),
                        FOREIGN KEY (object_store_id, object_data_key) REFERENCES object_data(object_store_id, key)
                    ) WITHOUT ROWID;
                    CREATE INDEX unique_index_data_value_locale_index
                        ON unique_index_data (index_id, value_locale, object_data_key, value)
                        WHERE value_locale IS NOT NULL;
                    CREATE TABLE file (id INTEGER PRIMARY KEY, refcount INTEGER NOT NULL);
                    CREATE TRIGGER object_data_insert_trigger AFTER INSERT ON object_data FOR EACH ROW WHEN NEW.file_ids IS NOT NULL BEGIN SELECT update_refcount(NULL, NEW.file_ids); END;
                    CREATE TRIGGER object_data_update_trigger AFTER UPDATE OF file_ids ON object_data FOR EACH ROW WHEN OLD.file_ids IS NOT NULL OR NEW.file_ids IS NOT NULL BEGIN SELECT update_refcount(OLD.file_ids, NEW.file_ids); END;
                    CREATE TRIGGER object_data_delete_trigger AFTER DELETE ON object_data FOR EACH ROW WHEN OLD.file_ids IS NOT NULL BEGIN SELECT update_refcount(OLD.file_ids, NULL); END;
                    CREATE TRIGGER file_update_trigger AFTER UPDATE ON file FOR EACH ROW WHEN NEW.refcount = 0 BEGIN DELETE FROM file WHERE id = OLD.id; END;
                    """
                )
                conn.execute(
                    "INSERT INTO database (name, origin, version, last_vacuum_time, last_analyze_time, last_vacuum_size) VALUES (?, ?, 1, ?, 0, 0)",
                    ("firebaseLocalStorageDb", spec.full_origin, now_us),
                )
                conn.execute(
                    "INSERT INTO object_store (id, auto_increment, name, key_path) VALUES (1, 0, 'firebaseLocalStorage', 'fbase_key')"
                )
                conn.executemany(
                    "INSERT INTO object_data (object_store_id, key, index_data_values, file_ids, data) VALUES (?, ?, NULL, NULL, ?)",
                    encoded_rows,
                )
                conn.commit()
                try:
                    conn.execute("PRAGMA wal_checkpoint(TRUNCATE)")
                except sqlite3.Error:
                    pass
                qc = conn.execute("PRAGMA quick_check").fetchone()
                if not qc or str(qc[0]).lower() != "ok":
                    raise MigrationError(f"写入后 Zen IndexedDB 自检失败 ({spec.dir_name})", "verify_failed")
            except Exception:
                conn.close()
                for ext in ("", "-wal", "-shm", "-journal"):
                    Path(str(tmp_sq) + ext).unlink(missing_ok=True)
                raise
            else:
                conn.close()

            for sidecar in ("-wal", "-shm", "-journal"):
                Path(str(tmp_sq) + sidecar).unlink(missing_ok=True)
            if os.name != "nt" and tmp_sq.is_file():
                tmp_sq.chmod(0o600)
            for sidecar in ("-wal", "-shm", "-journal"):
                Path(str(sq_path) + sidecar).unlink(missing_ok=True)
            os.replace(tmp_sq, sq_path)
            wrote_any = True
            fb_written_dirs.append(spec.dir_name)

    if wrote_any and not dry_run:
        _sync_zen_storage_sqlite_origins(zen_profile, fb_written_dirs, now_us=now_us)


def normalize_telegram_web_local_storage(
    orig_url: str,
    kv_items: Dict[str, str],
    stats: Optional[ProfileImportStats] = None,
) -> Dict[str, str]:
    host = (urllib.parse.urlsplit(orig_url).hostname or "").lower()
    if host in _DISCORD_WEB_HOSTS:
        out = dict(kv_items)
        act_uid = _extract_active_discord_user_id(out)
        tok_str = _extract_valid_discord_token_str(out, act_uid)
        if tok_str:
            if "token" not in out or not out.get("token"):
                out["token"] = json.dumps(tok_str)
            if act_uid:
                toks_map: Dict[str, Any] = {}
                if out.get("tokens"):
                    try:
                        parsed_tm = json.loads(out["tokens"])
                        if isinstance(parsed_tm, dict):
                            toks_map = dict(parsed_tm)
                    except Exception:
                        pass
                if toks_map.get(act_uid) != tok_str:
                    toks_map[act_uid] = tok_str
                    out["tokens"] = json.dumps(toks_map, ensure_ascii=False)
        elif act_uid and stats is not None:
            msg = (
                "检测到 Discord 处于标签页打开锁令牌状态（Discord 网页版在标签页打开期间会将登录 token 移入内存并从磁盘暂删，仅在关闭标签页时写回）："
                "若目标端提示重新登录，请先关闭来源浏览器中的 Discord 标签页（或退出来源浏览器）后重新迁移 discord.com。"
            )
            if msg not in stats.warnings:
                stats.warnings.append(msg)
        return out

    if host != "web.telegram.org":
        return kv_items

    out = dict(kv_items)
    has_dc_keys = any(re.match(r"^dc[1-5]_auth_key$", k) for k in out)
    has_account1 = "account1" in out

    if has_account1 and (not has_dc_keys or "user_auth" not in out):
        try:
            acc = json.loads(out["account1"])
            if isinstance(acc, dict):
                dc_id = acc.get("dcId")
                user_id = acc.get("userId")
                if dc_id and user_id and "user_auth" not in out:
                    out["user_auth"] = json.dumps({"dcID": int(dc_id), "id": user_id}, separators=(",", ":"))
                if dc_id and "dc" not in out:
                    out["dc"] = str(dc_id)
                for idx in range(1, 6):
                    ak = f"dc{idx}_auth_key"
                    ss = f"dc{idx}_server_salt"
                    if ak in acc and ak not in out and acc[ak]:
                        out[ak] = json.dumps(acc[ak]) if not str(acc[ak]).startswith('"') else str(acc[ak])
                    if ss in acc and ss not in out and acc[ss]:
                        out[ss] = json.dumps(acc[ss]) if not str(acc[ss]).startswith('"') else str(acc[ss])
                has_dc_keys = any(re.match(r"^dc[1-5]_auth_key$", k) for k in out)
        except Exception:
            pass

    kz_raw = str(out.get("kz_version") or "").strip().strip('"').upper()
    if kz_raw in ("Z", "A") and not has_dc_keys and not has_account1 and stats is not None:
        msg = "检测到 Telegram Web (/a/) 可能开启了本地密码锁 (Passcode)，明文会话未保存在 Local Storage；请先在 Arc 关闭 Telegram 网页本地密码锁后再重新迁移。"
        if msg not in stats.warnings:
            stats.warnings.append(msg)
    return out


def _expand_waf_cohorts_with_sso(
    target_cohorts: Optional[Set[Tuple[int, str]]],
    exclude_domain_filters: Sequence[str] = (),
) -> Optional[Set[Tuple[int, str]]]:
    if target_cohorts is None:
        return None
    expanded: Set[Tuple[int, str]] = set()
    for cid, bd in target_cohorts:
        if not bd or (exclude_domain_filters and not domain_matches_filter(bd, (), exclude_domain_filters)):
            continue
        expanded.add((cid, bd))
        expanded.add((0, bd))
        t1, _ = get_sso_companion_domains(bd)
        for peer in t1:
            if exclude_domain_filters and not domain_matches_filter(peer, (), exclude_domain_filters):
                continue
            expanded.add((cid, peer))
            expanded.add((0, peer))
    return expanded


def _moz_cookie_matches_waf_cohorts(host: str, oa: str, expanded_cohorts: Set[Tuple[int, str]]) -> bool:
    cid = _extract_user_context_id_from_oa(oa)
    bd = compute_base_domain(host)
    if bd and ((cid, bd) in expanded_cohorts or (0, bd) in expanded_cohorts):
        return True
    top_site = _decode_gecko_partition_key_to_top_site(oa)
    if top_site:
        top_host = (urllib.parse.urlsplit(top_site).hostname or "").lower()
        top_bd = compute_base_domain(top_host)
        if top_bd and ((cid, top_bd) in expanded_cohorts or (0, top_bd) in expanded_cohorts):
            return True
    return False


def purge_zen_waf_cookies(
    zen_profile: ZenProfileInfo,
    *,
    target_cohorts: Optional[Set[Tuple[int, str]]] = None,
    exclude_domain_filters: Sequence[str] = (),
    purge_cross_engine_dbind: bool = False,
    dry_run: bool = False,
) -> int:
    if not zen_profile.cookies_db_path.is_file():
        return 0
    expanded_cohorts = _expand_waf_cohorts_with_sso(target_cohorts, exclude_domain_filters=exclude_domain_filters)
    if dry_run:
        with SQLiteSnapshot(zen_profile.cookies_db_path) as snap_db:
            conn = SQLiteSnapshot.connect_readonly(snap_db)
            try:
                rows = conn.execute("SELECT id, name, host, originAttributes FROM moz_cookies").fetchall()
            finally:
                conn.close()
        cnt = 0
        for _, nm, host, oa in rows:
            nm_s = str(nm or "")
            host_s = str(host or "")
            if not (is_transient_waf_cookie(nm_s) or (purge_cross_engine_dbind and is_cross_engine_bound_cookie(host_s, nm_s))):
                continue
            if expanded_cohorts is not None and not _moz_cookie_matches_waf_cohorts(host_s, str(oa or ""), expanded_cohorts):
                continue
            if exclude_domain_filters and not domain_matches_filter(host_s, (), exclude_domain_filters):
                continue
            cnt += 1
        return cnt

    conn = sqlite3.connect(str(zen_profile.cookies_db_path), timeout=15.0)
    try:
        rows = conn.execute("SELECT id, name, host, originAttributes FROM moz_cookies").fetchall()
        del_ids: List[Tuple[int]] = []
        for row_id, nm, host, oa in rows:
            nm_s = str(nm or "")
            host_s = str(host or "")
            if not (is_transient_waf_cookie(nm_s) or (purge_cross_engine_dbind and is_cross_engine_bound_cookie(host_s, nm_s))):
                continue
            if expanded_cohorts is not None and not _moz_cookie_matches_waf_cohorts(host_s, str(oa or ""), expanded_cohorts):
                continue
            if exclude_domain_filters and not domain_matches_filter(host_s, (), exclude_domain_filters):
                continue
            del_ids.append((int(row_id),))
        if del_ids:
            conn.executemany("DELETE FROM moz_cookies WHERE id = ?", del_ids)
            conn.commit()
            try:
                conn.execute("PRAGMA wal_checkpoint(TRUNCATE)")
            except sqlite3.Error:
                pass
        return len(del_ids)
    finally:
        conn.close()


def scan_site_catalog(
    arc_profiles: Sequence[ArcProfileInfo],
    zen_profile: Optional[ZenProfileInfo] = None,
    *,
    is_cross_engine: bool = True,
) -> List[SiteCatalogEntry]:
    now_us = int(time.time() * 1_000_000)
    now_ms = now_us // 1000
    now_sec = now_ms // 1000

    zen_domain_stats: Dict[str, List[int]] = {}
    zen_ls_counts: Dict[str, int] = {}
    zen_fb_idb_domains: Set[str] = set()

    if zen_profile is not None:
        if zen_profile.cookies_db_path.is_file():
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

        zen_storage_def = zen_profile.path / "storage" / "default"
        if zen_storage_def.is_dir():
            for entry in zen_storage_def.iterdir():
                if not entry.is_dir() or not (entry.name.startswith("http+++") or entry.name.startswith("https+++")):
                    continue
                raw_part = entry.name.split("^", 1)[0]
                parts = raw_part.split("+++", 1)
                if len(parts) != 2:
                    continue
                host_part = parts[1]
                if host_part.startswith("[") and "]" in host_part:
                    host_clean = host_part[: host_part.index("]") + 1].replace("+", ":")
                else:
                    host_clean = host_part.split("+", 1)[0]
                bd = compute_base_domain(host_clean)
                if not bd:
                    continue
                fb_sq = entry / "idb" / gecko_idb_sqlite_filename("firebaseLocalStorageDb")
                if fb_sq.is_file():
                    zen_fb_idb_domains.add(bd)
                ls_db = entry / "ls" / "data.sqlite"
                if ls_db.is_file():
                    try:
                        with SQLiteSnapshot(ls_db, prefix="arc2zen-zls-") as snap_zls:
                            zconn = SQLiteSnapshot.connect_readonly(snap_zls)
                            try:
                                kcnt = int(zconn.execute("SELECT COUNT(*) FROM data").fetchone()[0] or 0)
                                zen_ls_counts[bd] = zen_ls_counts.get(bd, 0) + kcnt
                            finally:
                                zconn.close()
                    except Exception:
                        pass

    grouped: Dict[str, Dict[str, Any]] = {}

    def _ensure_bucket(bd: str) -> Dict[str, Any]:
        b = grouped.get(bd)
        if b is None:
            b = {
                "hosts": set(),
                "profiles": set(),
                "persistent": 0,
                "session": 0,
                "partitioned": 0,
                "expired": 0,
                "names": set(),
                "auth_names": set(),
                "ls_origins": set(),
                "ls_keys_total": 0,
                "ls_auth_keys": set(),
                "max_active_us": 0,
                "max_update_us": 0,
                "has_psidts": False,
                "waf_count": 0,
                "idb_auth_keys": set(),
                "nw_up_p": 0,
                "nw_up_s": 0,
                "nw_pt_p": 0,
                "nw_pt_s": 0,
                "wf_up_p": 0,
                "wf_up_s": 0,
                "wf_pt_p": 0,
                "wf_pt_s": 0,
            }
            grouped[bd] = b
        return b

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
                path_expr = "path" if "path" in avail_cols else "'/'"
                val_expr = "value" if "value" in avail_cols else "''"
                enc_expr = "encrypted_value" if "encrypted_value" in avail_cols else "x''"

                cur.execute(
                    f"""
                    SELECT
                        host_key, name, expires_utc, {persist_expr} AS has_expires,
                        is_secure, is_httponly, creation_utc, last_access_utc,
                        {upd_expr} AS last_update_utc, {part_expr} AS top_frame_site_key,
                        {path_expr} AS cookie_path, {val_expr} AS plain_val, {enc_expr} AS enc_val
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
            cookie_path, plain_val, enc_val,
        ) in rows:
            host_str = str(host_key or "").strip().lower()
            if not host_str:
                continue
            bd = compute_base_domain(host_str)
            if not bd:
                continue

            name_raw = str(name or "")
            path_str = str(cookie_path or "/")
            if not path_str.startswith("/"):
                path_str = "/" + path_str
            sec_int = 1 if int(is_secure or 0) else 0
            enc_bytes = bytes(enc_val) if isinstance(enc_val, (bytes, bytearray, memoryview)) else b""
            if enc_bytes[:3] == b"v20":
                continue
            probe_val = str(plain_val or "") if not enc_bytes else "x"
            if not name_raw and not probe_val:
                continue
            if not validate_cookie_record(host_str, name_raw, probe_val or "x", path_str, sec_int):
                continue

            top_site = str(top_frame_site_key or "").strip()
            is_part = False
            if top_site:
                if format_gecko_partition_key(top_site) is None:
                    continue
                is_part = True

            entry = _ensure_bucket(bd)
            is_sess = (int(has_expires if has_expires is not None else 1) == 0) or (int(expires_utc or 0) <= 0)
            if not is_sess:
                raw_exp_us = int(expires_utc) - CHROMIUM_EPOCH_OFFSET_US
                if raw_exp_us <= now_us or min(MAX_UNIX_MILLIS, raw_exp_us // 1000) <= now_ms:
                    entry["expired"] += 1
                    continue
                entry["persistent"] += 1
            else:
                entry["session"] += 1

            entry["hosts"].add(host_str)
            entry["profiles"].add(ap.dir_name)
            if is_part:
                entry["partitioned"] += 1

            name_str = name_raw.strip()
            if is_cross_engine and name_str and is_cross_engine_bound_cookie(host_str, name_str):
                is_waf = True
            else:
                is_waf = bool(name_str and is_transient_waf_cookie(name_str))
            if name_str:
                entry["names"].add(name_str)
                if is_waf:
                    entry["waf_count"] += 1
                if name_str in ("__Secure-1PSIDTS", "__Secure-3PSIDTS"):
                    entry["has_psidts"] = True
                if not is_waf and is_likely_auth_cookie_name(name_str, int(is_httponly or 0), sec_int):
                    entry["auth_names"].add(name_str)

            b_key = f"{'wf' if is_waf else 'nw'}_{'pt' if is_part else 'up'}_{'s' if is_sess else 'p'}"
            entry[b_key] += 1

            c_us = chromium_utc_to_unix_us(int(creation_utc or 0)) if creation_utc else 0
            la_us = chromium_utc_to_unix_us(int(last_access_utc or 0)) if last_access_utc else 0
            up_us = chromium_utc_to_unix_us(int(last_update_utc or 0)) if last_update_utc else c_us
            active_us = max(c_us, la_us, up_us)
            if active_us > entry["max_active_us"]:
                entry["max_active_us"] = active_us
            if up_us > entry["max_update_us"]:
                entry["max_update_us"] = up_us

        ls_map, ls_ts_map = read_arc_profile_local_storage(ap.profile_dir)
        for orig_url, kv in ls_map.items():
            parsed = urllib.parse.urlsplit(orig_url)
            ohost = (parsed.hostname or "").lower()
            if not ohost:
                continue
            bd = compute_base_domain(ohost)
            if not bd:
                continue
            entry = _ensure_bucket(bd)
            entry["hosts"].add(ohost)
            entry["profiles"].add(ap.dir_name)
            entry["ls_origins"].add(orig_url)
            entry["ls_keys_total"] += len(kv)
            for k_name in kv:
                if is_likely_auth_local_storage_key(k_name):
                    entry["ls_auth_keys"].add(k_name)
            ots = ls_ts_map.get(orig_url, 0)
            if ots > entry["max_active_us"]:
                entry["max_active_us"] = ots
            if ots > entry["max_update_us"]:
                entry["max_update_us"] = ots

        fb_map, fb_ts_map = read_arc_profile_firebase_auth(ap.profile_dir)
        for orig_url, fb_records in fb_map.items():
            ohost = (urllib.parse.urlsplit(orig_url).hostname or "").lower()
            if not ohost:
                continue
            bd = compute_base_domain(ohost)
            if not bd:
                continue
            entry = _ensure_bucket(bd)
            entry["hosts"].add(ohost)
            entry["profiles"].add(ap.dir_name)
            for fk in fb_records:
                if fk.startswith("firebase:authUser:"):
                    short_fk = fk.split(":")[0] + ":" + fk.split(":")[1]
                    entry["idb_auth_keys"].add(short_fk)
            fts = fb_ts_map.get(orig_url, 0)
            if fts > entry["max_active_us"]:
                entry["max_active_us"] = fts
            if fts > entry["max_update_us"]:
                entry["max_update_us"] = fts

    present_bds: Set[str] = {
        bd
        for bd, inf in grouped.items()
        if (inf["persistent"] + inf["session"] + inf["ls_keys_total"] + len(inf["idb_auth_keys"])) > 0
    }

    catalog: List[SiteCatalogEntry] = []
    for bd, info in grouped.items():
        live_cookies = info["persistent"] + info["session"]
        ls_total = info["ls_keys_total"]
        idb_auth_sorted = sorted(info["idb_auth_keys"])
        if live_cookies == 0 and ls_total == 0 and not idb_auth_sorted:
            continue
        z_stat = zen_domain_stats.get(bd)
        z_count = z_stat[0] if z_stat else 0
        z_max_ts = z_stat[1] if z_stat else 0
        z_ls_cnt = zen_ls_counts.get(bd, 0)
        z_idb = bd in zen_fb_idb_domains
        arc_newer = (info["max_update_us"] > z_max_ts) if z_count > 0 else True

        auth_cookies_sorted = sorted(info["auth_names"])
        ls_auth_sorted = sorted(info["ls_auth_keys"])
        other_names = sorted(info["names"] - info["auth_names"])
        ordered_names = (auth_cookies_sorted + other_names)[:40]

        has_auth = bool(auth_cookies_sorted or ls_auth_sorted or idb_auth_sorted)
        is_tracker = (bd in PURE_TRACKER_BASE_DOMAINS) and not has_auth and ls_total == 0
        is_dbsc = (bd in ("google.com", "youtube.com") or bd.startswith("google.")) and bool(info["has_psidts"])
        t1_all, t2_all = get_sso_companion_domains(bd)
        t1_present = [d for d in t1_all if d in present_bds]
        t2_present = [d for d in t2_all if d in present_bds]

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
                auth_cookie_names=auth_cookies_sorted[:20],
                has_auth_signal=has_auth,
                is_tracker_domain=is_tracker,
                last_active_ms=info["max_active_us"] // 1000,
                zen_existing_count=z_count,
                arc_has_newer=arc_newer,
                ls_origins=sorted(info["ls_origins"]),
                ls_key_count=ls_total,
                ls_auth_keys=ls_auth_sorted[:20],
                zen_ls_key_count=z_ls_cnt,
                is_dbsc_risk=is_dbsc,
                waf_cookie_count=info["waf_count"],
                idb_auth_keys=idb_auth_sorted,
                zen_idb_exists=z_idb,
                sso_linked_domains=t1_present,
                sso_optional_domains=t2_present,
                non_waf_unpart_persistent_count=info["nw_up_p"],
                non_waf_unpart_session_count=info["nw_up_s"],
                non_waf_part_persistent_count=info["nw_pt_p"],
                non_waf_part_session_count=info["nw_pt_s"],
                waf_unpart_persistent_count=info["wf_up_p"],
                waf_unpart_session_count=info["wf_up_s"],
                waf_part_persistent_count=info["wf_pt_p"],
                waf_part_session_count=info["wf_pt_s"],
            )
        )

    catalog.sort(
        key=lambda e: (
            0 if e.has_auth_signal else 1,
            1 if e.is_tracker_domain else 0,
            -(e.persistent_count + e.session_count + e.ls_key_count),
            -e.last_active_ms,
            e.base_domain,
        )
    )
    return catalog


# ---------------------------------------------------------------------------
# Cryptographic Engine (macOS CommonCrypto / Cryptography / OpenSSL / DPAPI)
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
    if not ciphertext or (len(ciphertext) % 16) != 0 or len(key) != 16 or len(iv) != 16:
        return None
    if sys.platform == "darwin":
        cc_dec = _build_macos_commoncrypto_cbc_decryptor()
        if cc_dec is not None:
            return cc_dec(key, iv, ciphertext)
    try:
        lib_name = ctypes.util.find_library("crypto") if sys.platform != "darwin" else None
        if lib_name:
            lib = ctypes.CDLL(lib_name)
            lib.EVP_CIPHER_CTX_new.restype = ctypes.c_void_p
            lib.EVP_CIPHER_CTX_free.argtypes = [ctypes.c_void_p]
            lib.EVP_aes_128_cbc.restype = ctypes.c_void_p
            lib.EVP_DecryptInit_ex.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p]
            lib.EVP_DecryptInit_ex.restype = ctypes.c_int
            lib.EVP_CIPHER_CTX_set_padding.argtypes = [ctypes.c_void_p, ctypes.c_int]
            lib.EVP_DecryptUpdate.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.POINTER(ctypes.c_int), ctypes.c_char_p, ctypes.c_int]
            lib.EVP_DecryptUpdate.restype = ctypes.c_int
            lib.EVP_DecryptFinal_ex.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.POINTER(ctypes.c_int)]
            lib.EVP_DecryptFinal_ex.restype = ctypes.c_int
            ctx = lib.EVP_CIPHER_CTX_new()
            if ctx:
                try:
                    if lib.EVP_DecryptInit_ex(ctx, lib.EVP_aes_128_cbc(), None, key, iv) == 1:
                        lib.EVP_CIPHER_CTX_set_padding(ctx, 0)
                        out_buf = ctypes.create_string_buffer(len(ciphertext) + 16)
                        out_len1 = ctypes.c_int(0)
                        out_len2 = ctypes.c_int(0)
                        if (
                            lib.EVP_DecryptUpdate(ctx, out_buf, ctypes.byref(out_len1), ciphertext, len(ciphertext)) == 1
                            and lib.EVP_DecryptFinal_ex(ctx, ctypes.cast(ctypes.addressof(out_buf) + out_len1.value, ctypes.c_char_p), ctypes.byref(out_len2)) == 1
                        ):
                            return remove_pkcs7_padding(out_buf.raw[: out_len1.value + out_len2.value])
                finally:
                    lib.EVP_CIPHER_CTX_free(ctx)
    except Exception:
        pass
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


@dataclasses.dataclass(frozen=True)
class ChromiumBrowserSpec:
    browser_id: str
    display_name: str
    keychain_services: Tuple[Tuple[str, str], ...]
    darwin_rels: Tuple[str, ...]
    win_rels: Tuple[str, ...]
    linux_rels: Tuple[str, ...]
    supports_arc_sidebar: bool = False


@dataclasses.dataclass(frozen=True)
class GeckoBrowserSpec:
    browser_id: str
    display_name: str
    darwin_rels: Tuple[str, ...]
    win_rels: Tuple[str, ...]
    linux_rels: Tuple[str, ...]
    macos_app_suffixes: Tuple[str, ...]
    linux_proc_names: Tuple[str, ...]
    win_exe_names: Tuple[str, ...]
    supports_zen_workspaces: bool = False


CHROMIUM_BROWSER_SPECS: Tuple[ChromiumBrowserSpec, ...] = (
    ChromiumBrowserSpec(
        browser_id="arc",
        display_name="Arc",
        keychain_services=(("Arc Safe Storage", "Arc"),),
        darwin_rels=("Library/Application Support/Arc",),
        win_rels=("Arc",),
        linux_rels=(".config/arc", ".config/Arc"),
        supports_arc_sidebar=True,
    ),
    ChromiumBrowserSpec(
        browser_id="chrome",
        display_name="Google Chrome",
        keychain_services=(("Chrome Safe Storage", "Chrome"),),
        darwin_rels=("Library/Application Support/Google/Chrome",),
        win_rels=("Google/Chrome",),
        linux_rels=(".config/google-chrome", ".var/app/com.google.Chrome/config/google-chrome"),
    ),
    ChromiumBrowserSpec(
        browser_id="helium",
        display_name="Helium",
        keychain_services=(("Helium Safe Storage", "Helium"), ("Chromium Safe Storage", "Chromium")),
        darwin_rels=("Library/Application Support/net.imput.helium",),
        win_rels=("Helium", "net.imput.helium"),
        linux_rels=(".config/net.imput.helium", ".config/helium"),
    ),
    ChromiumBrowserSpec(
        browser_id="brave",
        display_name="Brave",
        keychain_services=(("Brave Safe Storage", "Brave"),),
        darwin_rels=("Library/Application Support/BraveSoftware/Brave-Browser",),
        win_rels=("BraveSoftware/Brave-Browser",),
        linux_rels=(".config/BraveSoftware/Brave-Browser", ".var/app/com.brave.Browser/config/BraveSoftware/Brave-Browser"),
    ),
    ChromiumBrowserSpec(
        browser_id="edge",
        display_name="Microsoft Edge",
        keychain_services=(("Microsoft Edge Safe Storage", "Microsoft Edge"),),
        darwin_rels=("Library/Application Support/Microsoft Edge",),
        win_rels=("Microsoft/Edge",),
        linux_rels=(".config/microsoft-edge", ".var/app/com.microsoft.Edge/config/microsoft-edge"),
    ),
    ChromiumBrowserSpec(
        browser_id="dia",
        display_name="Dia",
        keychain_services=(("Dia Safe Storage", "Dia"), ("Arc Safe Storage", "Arc")),
        darwin_rels=("Library/Application Support/Dia",),
        win_rels=("Dia",),
        linux_rels=(".config/dia", ".config/Dia"),
    ),
    ChromiumBrowserSpec(
        browser_id="vivaldi",
        display_name="Vivaldi",
        keychain_services=(("Vivaldi Safe Storage", "Vivaldi"), ("Chrome Safe Storage", "Chrome")),
        darwin_rels=("Library/Application Support/Vivaldi",),
        win_rels=("Vivaldi",),
        linux_rels=(".config/vivaldi", ".var/app/com.vivaldi.Vivaldi/config/vivaldi"),
    ),
    ChromiumBrowserSpec(
        browser_id="chromium",
        display_name="Chromium",
        keychain_services=(("Chromium Safe Storage", "Chromium"),),
        darwin_rels=("Library/Application Support/Chromium",),
        win_rels=("Chromium",),
        linux_rels=(".config/chromium", "snap/chromium/common/chromium", ".var/app/org.chromium.Chromium/config/chromium"),
    ),
)

CHROMIUM_SPECS_BY_ID: Dict[str, ChromiumBrowserSpec] = {s.browser_id: s for s in CHROMIUM_BROWSER_SPECS}

GECKO_BROWSER_SPECS: Tuple[GeckoBrowserSpec, ...] = (
    GeckoBrowserSpec(
        browser_id="zen",
        display_name="Zen Browser",
        darwin_rels=("Library/Application Support/zen", "Library/Application Support/app.zen-browser.zen"),
        win_rels=("zen",),
        linux_rels=(".zen", ".config/zen", ".var/app/app.zen_browser.zen/.zen", ".var/app/app.zen_browser.zen/config/zen"),
        macos_app_suffixes=("/Zen.app/Contents/MacOS/zen", "/Zen Browser.app/Contents/MacOS/zen"),
        linux_proc_names=("zen", "zen-bin"),
        win_exe_names=("zen.exe",),
        supports_zen_workspaces=True,
    ),
    GeckoBrowserSpec(
        browser_id="firefox",
        display_name="Mozilla Firefox",
        darwin_rels=("Library/Application Support/Firefox",),
        win_rels=("Mozilla/Firefox",),
        linux_rels=(".mozilla/firefox", "snap/firefox/common/.mozilla/firefox", ".var/app/org.mozilla.firefox/.mozilla/firefox"),
        macos_app_suffixes=("/Firefox.app/Contents/MacOS/firefox", "/Firefox Nightly.app/Contents/MacOS/firefox", "/Firefox Developer Edition.app/Contents/MacOS/firefox", "/Firefox Beta.app/Contents/MacOS/firefox"),
        linux_proc_names=("firefox", "firefox-bin", "firefox-esr"),
        win_exe_names=("firefox.exe",),
    ),
    GeckoBrowserSpec(
        browser_id="floorp",
        display_name="Floorp",
        darwin_rels=("Library/Application Support/Floorp",),
        win_rels=("Floorp",),
        linux_rels=(".floorp", ".var/app/one.ablaze.floorp/.floorp"),
        macos_app_suffixes=("/Floorp.app/Contents/MacOS/floorp",),
        linux_proc_names=("floorp", "floorp-bin"),
        win_exe_names=("floorp.exe",),
    ),
    GeckoBrowserSpec(
        browser_id="librewolf",
        display_name="LibreWolf",
        darwin_rels=("Library/Application Support/librewolf", "Library/Application Support/LibreWolf"),
        win_rels=("librewolf", "LibreWolf"),
        linux_rels=(".librewolf", ".var/app/io.gitlab.librewolf-community/.librewolf"),
        macos_app_suffixes=("/LibreWolf.app/Contents/MacOS/librewolf",),
        linux_proc_names=("librewolf", "librewolf-bin"),
        win_exe_names=("librewolf.exe",),
    ),
    GeckoBrowserSpec(
        browser_id="waterfox",
        display_name="Waterfox",
        darwin_rels=("Library/Application Support/Waterfox",),
        win_rels=("Waterfox",),
        linux_rels=(".waterfox", ".var/app/net.waterfox.waterfox/.waterfox"),
        macos_app_suffixes=("/Waterfox.app/Contents/MacOS/waterfox",),
        linux_proc_names=("waterfox", "waterfox-bin"),
        win_exe_names=("waterfox.exe",),
    ),
)

GECKO_SPECS_BY_ID: Dict[str, GeckoBrowserSpec] = {s.browser_id: s for s in GECKO_BROWSER_SPECS}


class EphemeralArcKeyVault:
    def __init__(
        self,
        arc_user_data_dir: Path,
        keychain_service: str = "Arc Safe Storage",
        keychain_account: str = "Arc",
        explicit_passphrase: Optional[str] = None,
        keychain_candidates: Optional[Sequence[Tuple[str, str]]] = None,
    ) -> None:
        self.arc_user_data_dir = arc_user_data_dir
        self.keychain_service = keychain_service
        self.keychain_account = keychain_account
        self.keychain_candidates: Tuple[Tuple[str, str], ...] = (
            tuple(keychain_candidates)
            if keychain_candidates
            else ((keychain_service, keychain_account),)
        )
        self.explicit_passphrase = explicit_passphrase
        self._mac_cbc_key: Optional[bytearray] = None
        self._linux_v11_cbc_key: Optional[bytearray] = None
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
        linux_sec = self._fetch_linux_keyring_secret()
        if linux_sec is not None:
            try:
                v11_dk = hashlib.pbkdf2_hmac("sha1", bytes(linux_sec), CHROME_PBKDF2_SALT, 1, dklen=CHROME_AES128_KEY_LEN)
                self._linux_v11_cbc_key = bytearray(v11_dk)
            finally:
                for i in range(len(linux_sec)):
                    linux_sec[i] = 0
        self._unlocked = True

    def _fetch_linux_keyring_secret(self) -> Optional[bytearray]:
        app_tokens: List[str] = []
        svc_low = " ".join(f"{s} {a}" for s, a in self.keychain_candidates).lower()
        for kw, app_n in (
            ("brave", "brave"),
            ("edge", "microsoft-edge"),
            ("vivaldi", "vivaldi"),
            ("opera", "opera"),
            ("helium", "helium"),
            ("chromium", "chromium"),
            ("chrome", "chrome"),
        ):
            if kw in svc_low and app_n not in app_tokens:
                app_tokens.append(app_n)
        for fallback_app in ("chrome", "chromium"):
            if fallback_app not in app_tokens:
                app_tokens.append(fallback_app)
        st_bin = shutil.which("secret-tool")
        if st_bin:
            for app_n in app_tokens:
                try:
                    res = subprocess.run([st_bin, "lookup", "application", app_n], capture_output=True, text=True, timeout=2.5)
                    sec_s = (res.stdout or "").rstrip("\r\n")
                    if res.returncode == 0 and sec_s:
                        return bytearray(sec_s.encode("utf-8"))
                except Exception:
                    continue
        kw_bin = shutil.which("kwallet-query")
        if kw_bin:
            for svc_s, _ in self.keychain_candidates:
                folder_n = svc_s if "Safe Storage" in svc_s else f"{svc_s} Keys"
                for wallet_n in ("kdewallet", "Default"):
                    try:
                        res = subprocess.run([kw_bin, "-f", folder_n, "-r", svc_s, wallet_n], capture_output=True, text=True, timeout=2.5)
                        sec_s = (res.stdout or "").rstrip("\r\n")
                        if res.returncode == 0 and sec_s and not sec_s.startswith("Failed "):
                            return bytearray(sec_s.encode("utf-8"))
                    except Exception:
                        continue
        return None

    def _fetch_macos_keychain_secret(self) -> bytearray:
        commands: List[List[str]] = []
        seen_cmds: Set[Tuple[str, ...]] = set()
        for svc, acc in self.keychain_candidates:
            for c_item in (
                ["security", "find-generic-password", "-w", "-s", svc, "-a", acc] if acc else ["security", "find-generic-password", "-w", "-s", svc],
                ["security", "find-generic-password", "-w", "-s", svc],
            ):
                t_cmd = tuple(c_item)
                if t_cmd not in seen_cmds:
                    seen_cmds.add(t_cmd)
                    commands.append(c_item)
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

            secret_raw = res.stdout.rstrip("\r\n")
            if res.returncode == 0 and secret_raw:
                return bytearray(secret_raw.encode("utf-8"))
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
                if prefix == b"v11" and self._linux_v11_cbc_key is not None and self.explicit_passphrase is None:
                    cand_pt = self._cbc_decrypt(bytes(self._linux_v11_cbc_key), CHROME_CBC_IV, ev[3:])
                    if cand_pt is not None:
                        if db_version >= 24:
                            hd_chk = hashlib.sha256(host_key.encode("utf-8")).digest()
                            if len(cand_pt) >= 32 and hmac.compare_digest(cand_pt[:32], hd_chk):
                                plaintext = cand_pt
                        else:
                            try:
                                cand_pt.decode("utf-8")
                                plaintext = cand_pt
                            except UnicodeDecodeError:
                                pass
                if plaintext is None:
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
        for buf in (self._mac_cbc_key, self._linux_v11_cbc_key, self._win_gcm_key):
            if buf is not None:
                for i in range(len(buf)):
                    buf[i] = 0
        self._mac_cbc_key = None
        self._linux_v11_cbc_key = None
        self._win_gcm_key = None
        self._unlocked = False

    def __enter__(self) -> "EphemeralArcKeyVault":
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self.forget()


EphemeralChromiumKeyVault = EphemeralArcKeyVault


# ---------------------------------------------------------------------------
# Discovery: Arc Browser & Zen Browser
# ---------------------------------------------------------------------------

def _chromium_candidate_roots_for_spec(spec: ChromiumBrowserSpec) -> List[Path]:
    home = Path.home()
    out: List[Path] = []
    if sys.platform == "darwin":
        for rel in spec.darwin_rels:
            out.append(home / rel)
    elif os.name == "nt":
        local_app_data = Path(os.environ.get("LOCALAPPDATA", str(home / "AppData" / "Local")))
        if spec.browser_id == "arc":
            pkgs = local_app_data / "Packages"
            if pkgs.is_dir():
                for pkg in sorted(pkgs.iterdir(), key=lambda p: p.name.lower()):
                    if pkg.is_dir() and pkg.name.lower().startswith("thebrowsercompany.arc_"):
                        out.append(pkg / "LocalCache" / "Local" / "Arc")
        for rel in spec.win_rels:
            out.append(local_app_data / rel)
    else:
        for rel in spec.linux_rels:
            out.append(home / rel)
    return out


def _is_valid_chromium_root(p: Path) -> bool:
    try:
        if not p.is_dir():
            return False
        ud = p / "User Data" if (p / "User Data").is_dir() else p
        if (ud / "Default" / "Network" / "Cookies").is_file() or (ud / "Default" / "Cookies").is_file():
            return True
        if (ud / "Local State").is_file():
            return True
        return any(
            c.is_dir() and c.name.startswith("Profile ") and ((c / "Network" / "Cookies").is_file() or (c / "Cookies").is_file())
            for c in ud.iterdir()
        )
    except OSError:
        return False


def discover_installed_chromium_browsers() -> List[Tuple[ChromiumBrowserSpec, Path]]:
    found: List[Tuple[ChromiumBrowserSpec, Path]] = []
    for spec in CHROMIUM_BROWSER_SPECS:
        for cand in _chromium_candidate_roots_for_spec(spec):
            if _is_valid_chromium_root(cand):
                found.append((spec, cand))
                break
    return found


def infer_chromium_browser_spec(root_path: Path) -> ChromiumBrowserSpec:
    resolved = root_path.expanduser().resolve()
    for spec in CHROMIUM_BROWSER_SPECS:
        for cand in _chromium_candidate_roots_for_spec(spec):
            try:
                rc = cand.expanduser().resolve()
                if resolved == rc or rc in resolved.parents:
                    return spec
            except OSError:
                continue
    low = str(resolved).lower().replace("\\", "/") + "/"
    for token, bid in (
        ("/ego lite/", "ego-lite"),
        ("/ego-lite/", "ego-lite"),
        ("citro labs/ego/", "ego"),
        ("net.imput.helium/", "helium"),
        ("/helium/", "helium"),
        ("/comet/", "comet"),
        ("/tabbit/", "tabbit"),
        ("bravesoftware/", "brave"),
        ("brave-browser/", "brave"),
        ("microsoft edge/", "edge"),
        ("microsoft/edge/", "edge"),
        ("google/chrome/", "chrome"),
        ("google-chrome/", "chrome"),
        ("/vivaldi/", "vivaldi"),
        ("/dia/", "dia"),
        ("/arc/", "arc"),
        ("/chromium/", "chromium"),
    ):
        if token in low:
            return CHROMIUM_SPECS_BY_ID[bid]
    all_kc: List[Tuple[str, str]] = []
    for s in CHROMIUM_BROWSER_SPECS:
        for pair in s.keychain_services:
            if pair not in all_kc:
                all_kc.append(pair)
    return ChromiumBrowserSpec(
        browser_id="custom",
        display_name=resolved.name or "Chromium",
        keychain_services=tuple(all_kc),
        darwin_rels=(),
        win_rels=(),
        linux_rels=(),
        supports_arc_sidebar=(resolved / "StorableSidebar.json").is_file(),
    )


def default_arc_roots() -> List[Path]:
    out: List[Path] = []
    for spec in CHROMIUM_BROWSER_SPECS:
        out.extend(_chromium_candidate_roots_for_spec(spec))
    return out


def resolve_source_browser(explicit_source: Any = None) -> Tuple[ChromiumBrowserSpec, Path]:
    if explicit_source:
        explicit_str = str(explicit_source)
        key = _normalize_browser_id_alias(explicit_str)
        if key in CHROMIUM_SPECS_BY_ID and not Path(explicit_str).expanduser().exists():
            spec = CHROMIUM_SPECS_BY_ID[key]
            for cand in _chromium_candidate_roots_for_spec(spec):
                if _is_valid_chromium_root(cand):
                    return spec, cand.resolve()
            checked = ", ".join(str(c) for c in _chromium_candidate_roots_for_spec(spec))
            raise MigrationError(f"未检测到本地 {spec.display_name} 数据目录（已检查: {checked}）。", "arc_not_found")

        p = Path(explicit_str).expanduser().resolve()
        if (p / "User Data").is_dir():
            return infer_chromium_browser_spec(p), p
        if p.name == "User Data" and p.is_dir():
            return infer_chromium_browser_spec(p.parent), p.parent
        if (p / "Default").is_dir() or _is_valid_chromium_root(p):
            return infer_chromium_browser_spec(p), p
        raise MigrationError(f"指定的 Chromium 系数据目录无效（未找到 User Data / Default）: {p}", "arc_not_found")

    installed = discover_installed_chromium_browsers()
    if installed:
        ranked = sorted(
            installed,
            key=lambda item: _score_browser_endpoint("chromium", item[0].browser_id, item[1], for_source=True),
            reverse=True,
        )
        spec, root = ranked[0]
        return spec, root.resolve()
    checked = ", ".join(str(c) for c in default_arc_roots()[:6])
    raise MigrationError(f"未检测到本地 Chromium 系浏览器数据目录（已检查: {checked} 等）。可通过 --source 指定。", "arc_not_found")


def resolve_arc_root(explicit_arc_path: Any = None) -> Path:
    return resolve_source_browser(explicit_arc_path)[1]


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


def discover_arc_profiles(arc_root: Path, *, include_storage_counts: bool = True) -> List[ArcProfileInfo]:
    user_data = arc_root / "User Data" if (arc_root / "User Data").is_dir() else arc_root
    info_cache: Dict[str, Any] = {}
    local_state = user_data / "Local State"
    if local_state.is_file() and local_state.stat().st_size <= 16 * 1024 * 1024:
        try:
            ls_data = json.loads(local_state.read_text(encoding="utf-8"))
            prof_node = ls_data.get("profile") if isinstance(ls_data, dict) else None
            raw_ic = prof_node.get("info_cache") if isinstance(prof_node, dict) else None
            info_cache = raw_ic if isinstance(raw_ic, dict) else {}
        except Exception:
            info_cache = {}

    spaces_by_profile = parse_arc_sidebar_spaces(arc_root)
    candidates: List[Path] = []
    if _is_safe_child_dir(user_data, user_data / "Default"):
        candidates.append(user_data / "Default")
    seen_cands = {c.name for c in candidates}
    try:
        raw_children = list(user_data.iterdir())
    except PermissionError as exc:
        raise MigrationError(
            f"系统隐私权限拒绝读取浏览器目录 {user_data}，请在系统隐私设置中授予磁盘访问权限。",
            "permission_denied",
        ) from exc
    except OSError:
        raw_children = []
    for child in sorted(
        raw_children,
        key=lambda p: [int(t) if t.isdigit() else t for t in re.split(r"(\d+)", p.name)],
    ):
        if (child.name.startswith("Profile ") or child.name in info_cache) and child.name not in seen_cands and _is_safe_child_dir(user_data, child):
            candidates.append(child)
            seen_cands.add(child.name)

    profiles: List[ArcProfileInfo] = []
    for prof_dir in candidates:
        cookie_db = next((prof_dir / rel for rel in ("Network/Cookies", "Cookies") if (prof_dir / rel).is_file()), None)
        if cookie_db is None:
            if not ((prof_dir / "Preferences").is_file() or (prof_dir / "Local Storage" / "leveldb").is_dir()):
                continue
            cookie_db = (prof_dir / "Network" / "Cookies") if (prof_dir / "Network").is_dir() else (prof_dir / "Cookies")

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
        ls_orig_cnt = 0
        ls_key_cnt = 0
        fb_orig_cnt = 0
        if include_storage_counts:
            if cookie_db.is_file():
                q_sql = "SELECT COUNT(*), SUM(CASE WHEN LENGTH(encrypted_value) > 0 AND (value IS NULL OR value = '') THEN 1 ELSE 0 END) FROM cookies"
                row = None
                try:
                    uri = cookie_db.resolve().as_uri() + "?mode=ro"
                    c_ro = sqlite3.connect(uri, uri=True, timeout=0.15)
                    try:
                        row = c_ro.execute(q_sql).fetchone()
                    finally:
                        c_ro.close()
                except sqlite3.OperationalError:
                    try:
                        with SQLiteSnapshot(cookie_db) as snap_db:
                            conn = SQLiteSnapshot.connect_readonly(snap_db)
                            try:
                                row = conn.execute(q_sql).fetchone()
                            finally:
                                conn.close()
                    except Exception:
                        row = None
                except Exception:
                    row = None
                if row:
                    total_rows = int(row[0] or 0)
                    encrypted_rows = int(row[1] or 0)

            ls_origins_preview, _ = read_arc_profile_local_storage(prof_dir)
            fb_origins_preview, _ = read_arc_profile_firebase_auth(prof_dir)
            ls_orig_cnt = len(ls_origins_preview)
            ls_key_cnt = sum(len(kv) for kv in ls_origins_preview.values())
            fb_orig_cnt = len(fb_origins_preview)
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
                ls_origins_count=ls_orig_cnt,
                ls_keys_count=ls_key_cnt,
                firebase_idb_origins_count=fb_orig_cnt,
            )
        )

    if not profiles:
        raise MigrationError(f"在 {user_data} 下未找到任何包含 Cookies 数据库的 Arc Profile。", "arc_empty")
    return profiles


def _gecko_candidate_roots_for_spec(spec: GeckoBrowserSpec) -> List[Path]:
    home = Path.home()
    roots: List[Path] = []
    if sys.platform == "darwin":
        for rel in spec.darwin_rels:
            roots.append(home / rel)
    elif os.name == "nt":
        appdata = Path(os.environ.get("APPDATA", str(home / "AppData" / "Roaming")))
        for rel in spec.win_rels:
            roots.append(appdata / rel)
    else:
        xdg = Path(os.environ.get("XDG_CONFIG_HOME", str(home / ".config")))
        for rel in spec.linux_rels:
            if rel.startswith(".config/"):
                roots.append(xdg / rel[len(".config/"):])
            else:
                roots.append(home / rel)
    return roots


def default_zen_roots() -> List[Path]:
    roots: List[Path] = []
    for spec in GECKO_BROWSER_SPECS:
        roots.extend(_gecko_candidate_roots_for_spec(spec))
    return roots


def infer_gecko_browser_spec(target_path: Optional[Path]) -> GeckoBrowserSpec:
    if target_path is None:
        return GECKO_SPECS_BY_ID["zen"]
    resolved = target_path.expanduser().resolve()
    for spec in GECKO_BROWSER_SPECS:
        for cand in _gecko_candidate_roots_for_spec(spec):
            try:
                rc = cand.expanduser().resolve()
                if resolved == rc or rc in resolved.parents or resolved in rc.parents:
                    return spec
            except OSError:
                continue
    low = str(resolved).lower()
    for token, bid in (
        ("floorp", "floorp"),
        ("librewolf", "librewolf"),
        ("waterfox", "waterfox"),
        ("firefox", "firefox"),
        ("zen", "zen"),
    ):
        if token in low:
            return GECKO_SPECS_BY_ID[bid]
    return GECKO_SPECS_BY_ID["firefox"] if not (resolved / "zen-sessions.jsonlz4").is_file() else GECKO_SPECS_BY_ID["zen"]


def discover_installed_gecko_browsers() -> List[Tuple[GeckoBrowserSpec, Path, List["ZenProfileInfo"]]]:
    found: List[Tuple[GeckoBrowserSpec, Path, List[ZenProfileInfo]]] = []
    for spec in GECKO_BROWSER_SPECS:
        candidates_for_spec: List[Tuple[Tuple[int, float], Path, List[ZenProfileInfo]]] = []
        for root in _gecko_candidate_roots_for_spec(spec):
            try:
                if root.is_dir():
                    profs = _parse_zen_root(root)
                    if profs:
                        has_live_lock = int(any((p.path / "lock").is_symlink() or (p.path / ".parentlock").exists() for p in profs))
                        best_mtime = 0.0
                        for p in profs:
                            for fname in ("cookies.sqlite", "cookies.sqlite-wal", "prefs.js", "zen-sessions.jsonlz4"):
                                try:
                                    st = (p.path / fname).stat()
                                    if st.st_mtime > best_mtime:
                                        best_mtime = st.st_mtime
                                except OSError:
                                    continue
                        candidates_for_spec.append(((has_live_lock, best_mtime), root.resolve(), profs))
            except (OSError, MigrationError):
                continue
        if candidates_for_spec:
            candidates_for_spec.sort(key=lambda item: item[0], reverse=True)
            _, best_root, best_profs = candidates_for_spec[0]
            found.append((spec, best_root, best_profs))
    return found


def read_zen_containers_detail(containers_path: Path) -> Tuple[List[ZenContainerInfo], Set[int], int]:
    if not containers_path.is_file():
        return [], set(), 0
    try:
        data = json.loads(containers_path.read_text(encoding="utf-8"))
    except Exception:
        return [], set(), 0
    if not isinstance(data, dict):
        return [], set(), 0

    out: List[ZenContainerInfo] = []
    reserved_ids: Set[int] = set()
    l10n_defaults = {
        "user-context-personal": "Personal",
        "user-context-work": "Work",
        "user-context-banking": "Banking",
        "user-context-shopping": "Shopping",
    }
    raw_idents = data.get("identities")
    for ident in (raw_idents if isinstance(raw_idents, list) else []):
        if not isinstance(ident, dict):
            continue
        try:
            cid = int(ident.get("userContextId") or 0)
        except (TypeError, ValueError):
            continue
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
    try:
        raw_last = int(data.get("lastUserContextId") or 0)
    except (TypeError, ValueError):
        raw_last = 0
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


def resolve_target_browser_profiles(explicit_target: Any = None) -> Tuple[GeckoBrowserSpec, List[ZenProfileInfo]]:
    if explicit_target:
        explicit_str = str(explicit_target)
        key = _normalize_browser_id_alias(explicit_str)
        if key in GECKO_SPECS_BY_ID and not Path(explicit_str).expanduser().exists():
            spec = GECKO_SPECS_BY_ID[key]
            for root in _gecko_candidate_roots_for_spec(spec):
                if root.is_dir():
                    found = _parse_zen_root(root)
                    if found:
                        return spec, found
            checked = ", ".join(str(r) for r in _gecko_candidate_roots_for_spec(spec))
            raise MigrationError(f"未检测到本地 {spec.display_name} 配置目录（已检查: {checked}）。", "zen_not_found")

        p = Path(explicit_str).expanduser().resolve()
        spec = infer_gecko_browser_spec(p)
        if p.is_dir() and not (p / "profiles.ini").is_file() and not (p / "installs.ini").is_file() and not (p / "Profiles").is_dir():
            return spec, [_build_zen_profile_info(p.name, p, True)]
        if p.is_dir():
            profs = _parse_zen_root(p)
            if profs:
                return spec, profs
        raise MigrationError(f"指定的 Firefox / Gecko 目标路径无效: {p}", "zen_not_found")

    installed = discover_installed_gecko_browsers()
    if installed:
        ranked = sorted(
            installed,
            key=lambda item: _score_browser_endpoint("gecko", item[0].browser_id, item[1]),
            reverse=True,
        )
        spec, _, profs = ranked[0]
        return spec, profs

    checked = ", ".join(str(r) for r in default_zen_roots()[:6])
    raise MigrationError(
        f"未检测到本地 Firefox / Zen 等 Gecko 浏览器配置目录（已检查: {checked} 等）。请先启动一次目标浏览器，或通过 --target 指定。",
        "zen_not_found",
    )


def discover_zen_profiles(explicit_zen_path: Any = None) -> List[ZenProfileInfo]:
    return resolve_target_browser_profiles(explicit_zen_path)[1]


def _parse_zen_root(zen_root: Path) -> List[ZenProfileInfo]:
    installs_ini = zen_root / "installs.ini"
    ini_path = zen_root / "profiles.ini"
    install_defaults: List[Path] = []
    profiles: List[ZenProfileInfo] = []

    def _resolve_confined_rel_profile(raw_rel: str) -> Optional[Path]:
        norm = raw_rel.strip().replace("\\", "/")
        if not norm or norm.startswith("/") or Path(norm).is_absolute():
            return None
        cand = zen_root / norm
        return cand.resolve() if _is_safe_child_dir(zen_root, cand) else None

    if installs_ini.is_file():
        icp = configparser.RawConfigParser()
        try:
            icp.read(installs_ini, encoding="utf-8")
            for sec in icp.sections():
                if icp.has_option(sec, "Default"):
                    p = _resolve_confined_rel_profile(icp.get(sec, "Default"))
                    if p is not None and p not in install_defaults:
                        install_defaults.append(p)
        except (configparser.Error, UnicodeDecodeError, OSError):
            pass

    if ini_path.is_file():
        cp = configparser.RawConfigParser()
        try:
            cp.read(ini_path, encoding="utf-8")
            for sec in cp.sections():
                if sec.startswith("Install") and cp.has_option(sec, "Default"):
                    p = _resolve_confined_rel_profile(cp.get(sec, "Default"))
                    if p is not None and p not in install_defaults:
                        install_defaults.append(p)

            for sec in cp.sections():
                if not sec.startswith("Profile") or not cp.has_option(sec, "Path"):
                    continue
                raw_path = cp.get(sec, "Path").strip()
                if not raw_path:
                    continue
                is_rel = cp.get(sec, "IsRelative", fallback="1").strip() == "1"
                if is_rel:
                    prof_opt = _resolve_confined_rel_profile(raw_path)
                    if prof_opt is None:
                        continue
                    prof_path = prof_opt
                else:
                    prof_path = Path(raw_path).expanduser().resolve()
                    if not prof_path.is_dir():
                        continue
                name = cp.get(sec, "Name", fallback=prof_path.name).strip()
                is_def = (prof_path in install_defaults) or (
                    not install_defaults and cp.get(sec, "Default", fallback="0").strip() == "1"
                )
                profiles.append(_build_zen_profile_info(name, prof_path, is_def))
        except (configparser.Error, UnicodeDecodeError, OSError):
            pass

    if not profiles:
        profiles_dir = zen_root / "Profiles"
        try:
            scan_dir = profiles_dir if profiles_dir.is_dir() else zen_root
            children = sorted(scan_dir.iterdir())
        except PermissionError as exc:
            raise MigrationError(
                f"macOS 隐私权限 (TCC) 拒绝读取目标浏览器目录 {zen_root}，请在“系统设置 -> 隐私与安全性 -> 完全磁盘访问权限”中为终端授权。",
                "permission_denied",
            ) from exc
        except OSError:
            children = []
        for child in children:
            try:
                if child.is_dir() and (
                    (child / "prefs.js").is_file()
                    or (child / "cookies.sqlite").is_file()
                    or (child / "zen-sessions.jsonlz4").is_file()
                ):
                    profiles.append(_build_zen_profile_info(child.name, child.resolve(), len(profiles) == 0))
            except OSError:
                continue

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
    used_lower_names: Set[str] = {c.name.lower() for c in zen_profile.containers if c.name}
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
                if 0 < ws.container_tab_id < 0x7FFFFFFF and ws.container_tab_id not in used_cids:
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
        if matched_container and 0 < matched_container.user_context_id < 0x7FFFFFFF and matched_container.user_context_id not in used_cids:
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
            while next_new_cid < 0x7FFFFFFF and (next_new_cid in reserved_ids or next_new_cid in used_cids):
                next_new_cid += 1
            if next_new_cid >= 0x7FFFFFFF:
                wrap_cand = next(
                    (cand for cand in range(1, min(len(reserved_ids) + len(used_cids) + 4, 0x7FFFFFFF)) if cand not in reserved_ids and cand not in used_cids),
                    0,
                )
                if wrap_cand <= 0 or wrap_cand >= 0x7FFFFFFF:
                    raise MigrationError("目标 Gecko 容器 userContextId 空间已耗尽（上限 2147483646）。", "container_id_overflow")
                cid = wrap_cand
            else:
                cid = next_new_cid
                next_new_cid += 1
            cname = (
                arc_prof.display_name
                if arc_prof.display_name and arc_prof.display_name != arc_prof.dir_name
                else f"Arc {arc_prof.dir_name}"
            )
            if cname.lower() in used_lower_names:
                cname = f"{cname} ({cid})"
            used_lower_names.add(cname.lower())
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
    needed = [m for m in mappings if m.needs_container_creation and 0 < m.user_context_id < 0x7FFFFFFF]
    if not needed:
        return []

    data: Any = None
    if containers_path.is_file():
        try:
            data = json.loads(containers_path.read_text(encoding="utf-8"))
        except Exception:
            data = None
    if not isinstance(data, dict):
        data = {"version": 5, "lastUserContextId": 0, "identities": []}

    raw_idents = data.get("identities")
    if not isinstance(raw_idents, list):
        raw_idents = []
        data["identities"] = raw_idents
    identities = raw_idents

    def _safe_cid(obj: Dict[str, Any]) -> int:
        try:
            return int(obj.get("userContextId") or 0)
        except (TypeError, ValueError):
            return 0

    existing_all_ids = {_safe_cid(i) for i in identities if isinstance(i, dict) and _safe_cid(i) > 0}
    existing_public_ids = {
        _safe_cid(i) for i in identities if isinstance(i, dict) and _safe_cid(i) > 0 and bool(i.get("public", True))
    }
    bounded_existing = [cid for cid in existing_all_ids if cid < 0x7FFFFFFF]
    try:
        raw_last = int(data.get("lastUserContextId") or 0)
    except (TypeError, ValueError):
        raw_last = 0
    if raw_last < 0 or raw_last >= 0x7FFFFFFF:
        raw_last = 0
    last_id = max([raw_last, 0, *bounded_existing])

    created: List[ZenContainerInfo] = []
    for idx, m in enumerate(needed):
        if m.user_context_id in existing_public_ids:
            continue
        icon, color = CONTAINER_PALETTE[(m.user_context_id + idx) % len(CONTAINER_PALETTE)]
        if m.user_context_id in existing_all_ids:
            for ident in identities:
                if isinstance(ident, dict) and _safe_cid(ident) == m.user_context_id:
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
    containers_path.parent.mkdir(parents=True, exist_ok=True)
    tmp_path = containers_path.parent / f".{containers_path.name}.tmp-{os.getpid()}"
    tmp_path.write_text(json.dumps(data, ensure_ascii=False, separators=(",", ":")), encoding="utf-8")
    if os.name != "nt":
        tmp_path.chmod(0o600)
    os.replace(tmp_path, containers_path)
    return created


# ---------------------------------------------------------------------------
# Process Guard (POSIX SIGTERM without osascript), Backup & Rollback Engine
# ---------------------------------------------------------------------------

def _find_gecko_main_pids(spec: GeckoBrowserSpec) -> List[int]:
    pids: List[int] = []
    try:
        if sys.platform == "darwin":
            res = subprocess.run(["ps", "-ax", "-o", "pid=,comm="], capture_output=True, text=True, timeout=3)
            if res.returncode == 0:
                for line in res.stdout.splitlines():
                    parts = line.strip().split(None, 1)
                    if len(parts) == 2 and any(parts[1].endswith(sfx) for sfx in spec.macos_app_suffixes):
                        pids.append(int(parts[0]))
        elif os.name != "nt":
            for pname in spec.linux_proc_names:
                res = subprocess.run(["pgrep", "-x", pname], capture_output=True, text=True, timeout=3)
                if res.returncode == 0:
                    for tok in res.stdout.split():
                        if tok.isdigit() and int(tok) not in pids:
                            pids.append(int(tok))
    except Exception:
        pass
    return pids


def _find_zen_main_pids() -> List[int]:
    return _find_gecko_main_pids(GECKO_SPECS_BY_ID["zen"])


def _parse_gecko_lock_symlink_pid(
    lock_target: str,
    spec: Optional[GeckoBrowserSpec] = None,
    *,
    verify_comm: bool = False,
) -> Optional[int]:
    if ":+" not in lock_target:
        return None
    host_part, pid_part = lock_target.rsplit(":+", 1)
    if not pid_part.isdigit():
        return None
    pid_val = int(pid_part)
    if pid_val <= 1:
        return None
    hp_low = host_part.strip().lower()
    if hp_low and hp_low not in ("127.0.0.1", "::1", "[::1]", "0.0.0.0", "localhost"):
        try:
            import socket as _sock
            local_h = _sock.gethostname().lower()
            lh_stem = local_h.split(".", 1)[0]
            local_ips: Set[str] = set()
            try:
                local_ips.update(_sock.gethostbyname_ex(local_h)[2])
            except Exception:
                pass
            if hp_low != local_h and hp_low.split(".", 1)[0] != lh_stem and hp_low not in local_ips:
                return None
        except Exception:
            pass
    if not _is_pid_alive_not_zombie(pid_val):
        return None
    if verify_comm and spec is not None and os.name != "nt":
        try:
            pr = subprocess.run(["/bin/ps", "-p", str(pid_val), "-o", "comm="], capture_output=True, text=True, timeout=1.5)
            comm_low = (pr.stdout or "").strip().lower()
            if comm_low:
                sfxs = tuple(s.lower() for s in spec.macos_app_suffixes)
                lprocs = tuple(s.lower() for s in spec.linux_proc_names)
                gecko_tokens = ("firefox", "zen", "floorp", "librewolf", "waterfox", "gecko", "plugin-container")
                if not (
                    any(comm_low.endswith(s) for s in sfxs)
                    or Path(comm_low).name in lprocs
                    or any(t in comm_low for t in gecko_tokens)
                ):
                    return None
        except Exception:
            pass
    return pid_val


def _is_gecko_profile_locked(zen_profile_path: Optional[Path]) -> bool:
    if zen_profile_path is None:
        return False
    lock_symlink = zen_profile_path / "lock"
    if lock_symlink.is_symlink():
        try:
            if _parse_gecko_lock_symlink_pid(os.readlink(lock_symlink)) is not None:
                return True
        except OSError:
            pass
    parentlock = zen_profile_path / ".parentlock"
    if os.name != "nt" and parentlock.is_file():
        try:
            import fcntl
            fd = os.open(str(parentlock), os.O_RDWR)
            try:
                try:
                    fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    fcntl.flock(fd, fcntl.LOCK_UN)
                except BlockingIOError:
                    return True
                if sys.platform.startswith("linux"):
                    try:
                        lk_probe = struct.pack("hhllh", fcntl.F_WRLCK, 0, 0, 0, 0)
                        lk_res = fcntl.fcntl(fd, fcntl.F_GETLK, lk_probe)
                        if struct.unpack("hhllh", lk_res)[0] != fcntl.F_UNLCK:
                            return True
                    except Exception:
                        pass
            finally:
                os.close(fd)
        except OSError:
            pass
    return False


def _gecko_cmdline_has_conflicting_profile(cmd_line: str, resolved_prof: Path) -> bool:
    m = re.search(r"""(?:^|\s)--?profile(?:=|\s+)(?:"([^"]+)"|'([^']+)'|(\S+))""", cmd_line)
    if not m:
        return False
    raw_p = m.group(1) or m.group(2) or m.group(3) or ""
    if not raw_p:
        return False
    try:
        return Path(raw_p).expanduser().resolve() != resolved_prof
    except OSError:
        return False


def _find_gecko_pids_for_profile(spec: GeckoBrowserSpec, zen_profile_path: Optional[Path]) -> List[int]:
    main_pids = _find_gecko_main_pids(spec)
    if not main_pids or zen_profile_path is None:
        return main_pids
    try:
        resolved_prof = zen_profile_path.expanduser().resolve()
    except OSError:
        return main_pids
    if (resolved_prof / "profiles.ini").is_file() or (resolved_prof / "installs.ini").is_file() or (resolved_prof / "Profiles").is_dir():
        return main_pids
    own_lpid: Optional[int] = None
    own_sym = resolved_prof / "lock"
    if own_sym.is_symlink():
        try:
            own_lpid = _parse_gecko_lock_symlink_pid(os.readlink(own_sym))
        except OSError:
            own_lpid = None
    other_locked_pids: Set[int] = set()
    try:
        if resolved_prof.parent.is_dir():
            for sib in resolved_prof.parent.iterdir():
                if not sib.is_dir():
                    continue
                try:
                    if sib.resolve() == resolved_prof:
                        continue
                    sib_sym = sib / "lock"
                    if sib_sym.is_symlink():
                        spid = _parse_gecko_lock_symlink_pid(os.readlink(sib_sym))
                        if spid is not None:
                            other_locked_pids.add(spid)
                except OSError:
                    continue
    except OSError:
        pass
    filtered: List[int] = []
    for mpid in main_pids:
        if mpid != own_lpid and mpid in other_locked_pids:
            continue
        if os.name != "nt":
            try:
                cr = subprocess.run(["/bin/ps", "-p", str(mpid), "-o", "command="], capture_output=True, text=True, timeout=1.5)
                if _gecko_cmdline_has_conflicting_profile(cr.stdout or "", resolved_prof):
                    continue
            except Exception:
                pass
        filtered.append(mpid)
    return filtered


def is_zen_running(zen_profile_path: Optional[Path] = None) -> bool:
    spec = infer_gecko_browser_spec(zen_profile_path)
    if zen_profile_path is not None:
        if _is_gecko_profile_locked(zen_profile_path):
            return True
        try:
            resolved_prof = zen_profile_path.expanduser().resolve()
            in_default_root = any(
                resolved_prof == root.expanduser().resolve()
                or root.expanduser().resolve() in resolved_prof.parents
                for root in _gecko_candidate_roots_for_spec(spec)
            )
            if not in_default_root:
                return False
        except OSError:
            pass

    if os.name == "nt":
        try:
            for exe in spec.win_exe_names:
                res = subprocess.run(["tasklist", "/FI", f"IMAGENAME eq {exe}", "/NH"], capture_output=True, text=True, timeout=5)
                if exe.lower() in (res.stdout or "").lower():
                    return True
            return False
        except Exception:
            return False

    return bool(_find_gecko_pids_for_profile(spec, zen_profile_path))


def _is_pid_alive_not_zombie(pid: int) -> bool:
    if pid <= 0:
        return False
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        return True
    except OSError:
        return False
    if os.name != "nt":
        try:
            res = subprocess.run(["ps", "-o", "state=", "-p", str(pid)], capture_output=True, text=True, timeout=2)
            st = (res.stdout or "").strip().upper()
            if not st or st.startswith("Z"):
                return False
        except Exception:
            pass
    return True


is_gecko_running = is_zen_running


def _extract_outermost_macos_app_bundle(exec_or_app_path: str) -> Optional[Path]:
    p = Path(exec_or_app_path)
    app_ancestors = [anc for anc in (p, *p.parents) if anc.name.lower().endswith(".app")]
    if app_ancestors:
        outermost = app_ancestors[-1]
        if outermost.is_dir():
            return outermost
    return None


def _capture_running_gecko_launch_hint(spec: GeckoBrowserSpec) -> Optional[str]:
    try:
        if sys.platform == "darwin":
            res = subprocess.run(["ps", "-ax", "-o", "pid=,comm="], capture_output=True, text=True, timeout=3)
            if res.returncode == 0:
                for line in res.stdout.splitlines():
                    parts = line.strip().split(None, 1)
                    if len(parts) == 2 and any(parts[1].endswith(sfx) for sfx in spec.macos_app_suffixes):
                        bundle = _extract_outermost_macos_app_bundle(parts[1])
                        return str(bundle) if bundle else parts[1]
        elif os.name != "nt":
            for pid in _find_gecko_main_pids(spec):
                try:
                    exe_p = os.readlink(f"/proc/{pid}/exe")
                    if exe_p and Path(exe_p).is_file():
                        return exe_p
                except OSError:
                    continue
    except Exception:
        pass
    return None


def _cleanup_dead_gecko_locks(zen_profile_path: Optional[Path]) -> None:
    if zen_profile_path is None or not zen_profile_path.is_dir():
        return
    lock_sym = zen_profile_path / "lock"
    if lock_sym.is_symlink():
        try:
            target = os.readlink(lock_sym)
            if _parse_gecko_lock_symlink_pid(target) is not None:
                return
            if ":+" in target:
                lock_sym.unlink(missing_ok=True)
        except OSError:
            pass


def quit_zen_gracefully(zen_profile_path: Optional[Path] = None, timeout_sec: float = 12.0) -> Optional[str]:
    spec = infer_gecko_browser_spec(zen_profile_path)
    in_known_root = (
        True
        if zen_profile_path is None
        else _is_path_under_known_browser_roots("gecko", spec.browser_id, zen_profile_path)
    )
    launch_hint = _capture_running_gecko_launch_hint(spec) if in_known_root else None
    self_pid = os.getpid()
    if zen_profile_path is not None:
        lock_sym = zen_profile_path / "lock"
        if lock_sym.is_symlink():
            try:
                lpid = _parse_gecko_lock_symlink_pid(os.readlink(lock_sym), spec, verify_comm=in_known_root)
                if lpid is not None and lpid > 1 and lpid != self_pid:
                    os.kill(lpid, signal.SIGTERM)
            except OSError:
                pass
    if in_known_root:
        if os.name == "nt":
            for exe in spec.win_exe_names:
                subprocess.run(["taskkill", "/IM", exe], capture_output=True, timeout=5)
        else:
            for pid in _find_gecko_pids_for_profile(spec, zen_profile_path):
                if pid <= 1 or pid == self_pid:
                    continue
                try:
                    os.kill(pid, signal.SIGTERM)
                except OSError:
                    pass

    deadline = time.monotonic() + timeout_sec
    while time.monotonic() < deadline:
        if not is_zen_running(zen_profile_path):
            _cleanup_dead_gecko_locks(zen_profile_path)
            clear_runtime_caches(running_only=True)
            return launch_hint
        time.sleep(0.35)
    raise MigrationError(f"等待 {spec.display_name} 进程退出超时，请手动关闭浏览器后重试。", "zen_running")


quit_gecko_gracefully = quit_zen_gracefully


def _is_discord_gecko_origin_dir_name(dir_name: str) -> bool:
    base_part = dir_name.lower().split("^", 1)[0]
    parts = base_part.split("+++", 1)
    if len(parts) != 2 or parts[0] not in ("http", "https"):
        return False
    host_only = parts[1].split("+", 1)[0]
    return host_only in ("discord.com", "discordapp.com", "ptb.discord.com", "canary.discord.com")


def create_zen_backup(
    zen_profile: ZenProfileInfo,
    touched_ls_dir_names: Sequence[str] = (),
    *,
    include_extensions: bool = False,
    touched_xpi_names: Sequence[str] = (),
) -> Path:
    stamp = dt.datetime.now().strftime("%Y%m%d-%H%M%S")
    backups_root = zen_profile.path / "c2f-session-backups"
    backup_dir = backups_root / f"backup-{stamp}"
    suffix_idx = 1
    while backup_dir.exists():
        backup_dir = backups_root / f"backup-{stamp}-{suffix_idx}"
        suffix_idx += 1
    backup_dir.mkdir(parents=True, exist_ok=True)
    if os.name != "nt":
        backups_root.chmod(0o700)
        backup_dir.chmod(0o700)

    backed_up_files: List[Dict[str, Any]] = []
    core_files = [
        "cookies.sqlite",
        "cookies.sqlite-wal",
        "cookies.sqlite-shm",
        "cookies.sqlite-journal",
        "containers.json",
        "storage.sqlite",
        "storage.sqlite-wal",
        "storage.sqlite-shm",
        "storage.sqlite-journal",
        "permissions.sqlite",
        "permissions.sqlite-wal",
        "permissions.sqlite-shm",
        "permissions.sqlite-journal",
        "AlternateServices.txt",
        "prefs.js",
        "zen-sessions.jsonlz4",
        "zen-sessions-backup/clean.jsonlz4",
        "sessionstore.jsonlz4",
        "sessionstore-backups/recovery.jsonlz4",
        "sessionstore-backups/recovery.baklz4",
        "sessionstore-backups/previous.jsonlz4",
    ]
    zsb_backup_dir = zen_profile.path / "zen-sessions-backup"
    if zsb_backup_dir.is_dir():
        for zsb_f in sorted(zsb_backup_dir.glob("*.jsonlz4")):
            if zsb_f.is_file():
                core_files.append(f"zen-sessions-backup/{zsb_f.name}")
    if include_extensions:
        core_files.extend([
            "extensions.json",
            "extension-preferences.json",
            "addonStartup.json.lz4",
            "storage-sync-v2.sqlite",
            "storage-sync-v2.sqlite-wal",
            "storage-sync-v2.sqlite-shm",
            "storage-sync-v2.sqlite-journal",
        ])
        for xpi_nm in sorted(set(touched_xpi_names)):
            clean_nm = Path(xpi_nm).name
            if clean_nm:
                core_files.append(f"extensions/{clean_nm}")
    for rel in dict.fromkeys(core_files):
        src = zen_profile.path / rel
        if src.is_file():
            dst = backup_dir / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src, dst)
            if os.name != "nt":
                dst.chmod(0o600)
            digest = hashlib.sha256(dst.read_bytes()).hexdigest()
            backed_up_files.append({"name": rel, "existed": True, "sha256": digest, "size": dst.stat().st_size})
        else:
            backed_up_files.append({"name": rel, "existed": False})

    ls_backup_records: List[Dict[str, Any]] = []
    eff_ls_dir_names = set(touched_ls_dir_names)
    default_root = zen_profile.path / "storage" / "default"
    if default_root.is_dir():
        try:
            for d_cand in default_root.iterdir():
                if not d_cand.is_dir() or not (d_cand / "cache").is_dir():
                    continue
                if _is_discord_gecko_origin_dir_name(d_cand.name):
                    eff_ls_dir_names.add(d_cand.name)
        except OSError:
            pass
    if eff_ls_dir_names:
        ls_backup_root = backup_dir / "ls_origins"
        for dname in sorted(eff_ls_dir_names):
            src_dir = default_root / dname
            if src_dir.is_dir():
                dst_dir = ls_backup_root / dname
                shutil.copytree(src_dir, dst_dir)
                file_hashes: Dict[str, str] = {}
                for root_p, _, fnames in os.walk(dst_dir):
                    for fn in sorted(fnames):
                        fp = Path(root_p) / fn
                        if os.name != "nt":
                            fp.chmod(0o600)
                        rel_p = str(fp.relative_to(dst_dir))
                        file_hashes[rel_p] = hashlib.sha256(fp.read_bytes()).hexdigest()
                ls_backup_records.append({"dir_name": dname, "existed": True, "files": file_hashes})
            else:
                ls_backup_records.append({"dir_name": dname, "existed": False})

    manifest = {
        "tool": "chromium2firefox_sessions",
        "version": TOOL_VERSION,
        "created_at": dt.datetime.now(dt.timezone.utc).isoformat(),
        "zen_profile_path": str(zen_profile.path),
        "files": backed_up_files,
        "ls_origins": ls_backup_records,
    }
    manifest_path = backup_dir / "manifest.json"
    manifest_path.write_text(json.dumps(manifest, indent=2, ensure_ascii=False), encoding="utf-8")
    if os.name != "nt":
        manifest_path.chmod(0o600)
    return backup_dir


def _gecko_local_cache_profile_dirs(zen_profile_dir: Path) -> List[Path]:
    """Resolve OS Local Cache directories corresponding to a Gecko Roaming profile directory
    (e.g. macOS `~/Library/Caches/zen/Profiles/<prof>` for `~/Library/Application Support/zen/Profiles/<prof>`,
    Windows `AppData/Local/...`, Linux `~/.cache/...`, plus sibling `Caches/<prof>` test layouts)."""
    cands: List[Path] = [zen_profile_dir]
    parts = list(zen_profile_dir.parts)
    if "Application Support" in parts:
        cands.append(Path(*("Caches" if p == "Application Support" else p for p in parts)))
    if "Roaming" in parts:
        cands.append(Path(*("Local" if p == "Roaming" else p for p in parts)))
    home_s = str(Path.home())
    prof_s = str(zen_profile_dir)
    if prof_s.startswith(home_s + os.sep):
        rel = prof_s[len(home_s) + 1 :]
        if rel.startswith(".config" + os.sep):
            cands.append(Path.home() / ".cache" / rel[len(".config") + 1 :])
        elif rel.startswith("."):
            first_seg, _, rest = rel.partition(os.sep)
            if first_seg in (".mozilla", ".zen", ".floorp", ".librewolf", ".waterfox") and rest:
                cands.append(Path.home() / ".cache" / first_seg.lstrip(".") / rest)
    cands.append(zen_profile_dir.parent / "Caches" / zen_profile_dir.name)
    seen: Set[str] = set()
    out: List[Path] = []
    for c in cands:
        cs = str(c)
        if cs not in seen:
            seen.add(cs)
            out.append(c)
    return out


def _invalidate_gecko_webext_startup_caches(zen_profile_dir: Path) -> None:
    """Invalidate both `<profile>/addonStartup.json.lz4` and `<LocalCacheDir>/startupCache/webext.sc.lz4`
    (Bugzilla 1717672: Gecko caches `StartupCache.permissions` & `StartupCache.manifests` inside the OS
    Local Cache `startupCache/webext.sc.lz4`, so updating `extension-preferences.json` offline requires
    clearing `webext.sc.lz4` for MV3 `allowedOrigins` / `<all_urls>` grants to take effect on next boot)."""
    (zen_profile_dir / "addonStartup.json.lz4").unlink(missing_ok=True)
    for cdir in _gecko_local_cache_profile_dirs(zen_profile_dir):
        sc = cdir / "startupCache"
        if sc.is_dir():
            for fn in ("webext.sc.lz4", "addonStartup.json.lz4"):
                try:
                    (sc / fn).unlink(missing_ok=True)
                except OSError:
                    pass


GECKO_CACHE2_OVERLIMIT_EVICTION_THRESHOLD = 18000


def purge_gecko_http_cache2(
    zen_profile_dir: Path,
    target_base_domains: Optional[Set[str]] = None,
    *,
    exclude_base_domains: Optional[Set[str]] = None,
    dry_run: bool = False,
) -> int:
    """Purge stale Gecko `cache2` HTTP disk cache entries in OS Local Cache (`ProfLD/cache2`) and
    Roaming profile (`ProfD/cache2`).

    Why this is essential for offline session migration:
    1. SPAs like Discord return `Cache-Control: private` with `Last-Modified` and no `no-cache`/`max-age`,
       causing Gecko RFC 9111 10% heuristic freshness to serve stale pre-migration / logged-out / MITM-injected
       HTML & SpiderMonkey `alt-data` bytecode for hours even after external filters are disabled.
    2. When `cache2/entries` reaches ~1 GiB (>= 18k files), Gecko 143-150's `FrecencyStorage` eviction loop
       (Bugzilla 2031577) spins on `Cache2 I/O` and blocks SPA startup assets. When over threshold, encrypted,
       or migrating all sites (`target_base_domains=None`), clearing `cache2` contents (`entries/*`, `doomed/*`,
       `index*`) while keeping `cache2/entries/` directories avoids both stale HTML and eviction deadlocks.
    """
    excluded_bds: Set[str] = {strip_brackets_and_dots(x).lower() for x in (exclude_base_domains or ()) if x}
    expanded_domains: Optional[Set[str]] = None
    needle_re_bytes: Optional[re.Pattern[bytes]] = None
    needle_re_str: Optional[re.Pattern[str]] = None
    if target_base_domains is not None:
        expanded_domains = set()
        for raw_bd in target_base_domains:
            bd = strip_brackets_and_dots(raw_bd).lower()
            if not bd or bd in excluded_bds:
                continue
            expanded_domains.add(bd)
            t1, _ = get_sso_companion_domains(bd)
            for peer in t1:
                if peer.lower() not in excluded_bds:
                    expanded_domains.add(peer.lower())
        if not expanded_domains:
            return 0
        dom_alts_str = "|".join(re.escape(d) for d in sorted(expanded_domains | {"injections.adguard.org"}))
        needle_re_str = re.compile(rf"(?:^|[^a-z0-9-])(?:{dom_alts_str})(?:$|[^a-z0-9.-])", re.IGNORECASE)
        dom_alts_b = b"|".join(re.escape(d.encode("utf-8")) for d in sorted(expanded_domains | {"injections.adguard.org"}))
        needle_re_bytes = re.compile(b"(?:^|[^a-z0-9-])(?:" + dom_alts_b + b")(?:$|[^a-z0-9.-])", re.IGNORECASE)

    removed = 0
    for cdir in _gecko_local_cache_profile_dirs(zen_profile_dir):
        c2 = cdir / "cache2"
        if not c2.is_dir():
            continue
        entries_dir = c2 / "entries"
        doomed_dir = c2 / "doomed"
        entry_files: List[Path] = []
        if entries_dir.is_dir():
            try:
                entry_files = [p for p in entries_dir.iterdir() if p.is_file()]
            except OSError:
                entry_files = []

        is_encrypted = False
        idx_file = c2 / "index"
        if idx_file.is_file():
            try:
                hdr_b = idx_file.read_bytes()[:20]
                if len(hdr_b) == 20 and struct.unpack(">5I", hdr_b)[4] != 0:
                    is_encrypted = True
            except OSError:
                pass

        full_wipe = (
            expanded_domains is None
            or is_encrypted
            or len(entry_files) >= GECKO_CACHE2_OVERLIMIT_EVICTION_THRESHOLD
        )
        if full_wipe:
            removed += len(entry_files)
            if not dry_run:
                for ef in entry_files:
                    try:
                        ef.unlink(missing_ok=True)
                    except OSError:
                        pass
                if doomed_dir.is_dir():
                    for df in doomed_dir.iterdir():
                        try:
                            if df.is_file():
                                df.unlink(missing_ok=True)
                        except OSError:
                            pass
                for idx_nm in ("index", "index.log", "index.tmp"):
                    try:
                        (c2 / idx_nm).unlink(missing_ok=True)
                    except OSError:
                        pass
            continue

        for ef in entry_files:
            try:
                sz = ef.stat().st_size
                if sz < 4:
                    continue
                with ef.open("rb") as fp:
                    fp.seek(sz - 4)
                    meta_off = struct.unpack(">I", fp.read(4))[0]
                    if 0 <= meta_off < sz and (sz - meta_off) <= 262144:
                        fp.seek(meta_off)
                        tail = fp.read(sz - meta_off)
                    else:
                        read_len = min(sz, 32768)
                        fp.seek(sz - read_len)
                        tail = fp.read(read_len)
                if needle_re_bytes is not None and needle_re_bytes.search(tail):
                    removed += 1
                    if not dry_run:
                        ef.unlink(missing_ok=True)
            except OSError:
                continue

    alt_svc_file = zen_profile_dir / "AlternateServices.txt"
    if not dry_run and alt_svc_file.is_file():
        try:
            lines = alt_svc_file.read_text(encoding="utf-8", errors="ignore").splitlines()
            if expanded_domains is None:
                if excluded_bds:
                    excl_re = re.compile(rf"(?:^|[^a-z0-9-])(?:{'|'.join(re.escape(d) for d in sorted(excluded_bds))})(?:$|[^a-z0-9.-])", re.IGNORECASE)
                    kept_alt = [ln for ln in lines if excl_re.search(ln)]
                else:
                    kept_alt = []
            else:
                kept_alt = [
                    ln for ln in lines
                    if not (needle_re_str is not None and needle_re_str.search(ln))
                ]
            if len(kept_alt) != len(lines):
                tmp_alt = zen_profile_dir / f".AlternateServices.txt.tmp-{os.getpid()}"
                tmp_alt.write_text(("\n".join(kept_alt) + "\n") if kept_alt else "", encoding="utf-8")
                os.replace(tmp_alt, alt_svc_file)
        except OSError:
            pass

    # Purge stale Discord CacheStorage (`storage/default/https+++discord.com*/cache`, e.g. `libdiscore-wasm-fetch`)
    # even when migrating cookies-only or with `skip` policy, and resync `storage.sqlite` origin usage.
    if "discord.com" not in excluded_bds and (expanded_domains is None or ("discord.com" in expanded_domains or "discordapp.com" in expanded_domains)):
        default_storage = zen_profile_dir / "storage" / "default"
        touched_origin_dirs: List[str] = []
        if default_storage.is_dir():
            for odir in list(default_storage.iterdir()):
                if not odir.is_dir():
                    continue
                if not _is_discord_gecko_origin_dir_name(odir.name):
                    continue
                c_sub = odir / "cache"
                if c_sub.is_dir():
                    removed += 1
                    if not dry_run:
                        shutil.rmtree(c_sub, ignore_errors=True)
                        touched_origin_dirs.append(odir.name)
        if touched_origin_dirs and not dry_run:
            try:
                zp_stub = ZenProfileInfo(
                    name=zen_profile_dir.name,
                    path=zen_profile_dir,
                    is_default=True,
                    cookies_db_path=zen_profile_dir / "cookies.sqlite",
                    containers_path=zen_profile_dir / "containers.json",
                    sessions_path=zen_profile_dir / "zen-sessions.jsonlz4",
                    schema_version=16,
                    containers=[],
                    workspaces=[],
                )
                _sync_zen_storage_sqlite_origins(zp_stub, touched_origin_dirs, now_us=int(time.time() * 1_000_000))
            except Exception:
                pass

    return removed


def ensure_gecko_proxy_websocket_prefs(zen_profile_dir: Path, *, dry_run: bool = False) -> bool:
    """Harden Gecko proxy connection pool, HTTP/2 WebSocket & macOS System SOCKS5 remote-DNS prefs in `prefs.js`.

    1. `network.http.max-persistent-connections-per-proxy >= 256` & `max-urgent-start-excessive-connections-per-host >= 12`
       prevent Gecko's 32-slot local proxy ceiling (Bugzilla 423377 / 2051402) from starving `wss://gateway.discord.gg`.
    2. `network.http.http2.websockets = false` avoids RFC 8441 Extended CONNECT coalescing stalls (Bugzilla 1655372 / 1698307).
    3. On macOS with System Proxy (`network.proxy.type = 5`, e.g. Clash Verge / Mihomo `mixed-port`), `scutil --proxy`
       exposes a versionless `SOCKSProxy`, causing Gecko to route `wss://` over legacy `socks4` (`default_pac_script_socks_version = 4`,
       Bugzilla 1700857) with local DNS (`socks_remote_dns = false`, Bugzilla 1741375), breaking Fake-IP & IPv6 WebSockets after sleep/wake.
       Setting `default_pac_script_socks_version = 5`, `socks5_remote_dns = true`, and `socks_remote_dns = true` enforces SOCKS5h remote DNS.
    """
    prefs_p = zen_profile_dir / "prefs.js"
    if not prefs_p.is_file():
        return False
    try:
        raw_text = prefs_p.read_text(encoding="utf-8", errors="ignore")
    except OSError:
        return False

    target_min_ints = {
        "network.http.max-persistent-connections-per-proxy": 256,
        "network.http.max-urgent-start-excessive-connections-per-host": 12,
    }
    target_exact_vals: Dict[str, Tuple[Any, str]] = {
        "network.http.http2.websockets": (False, "false"),
        "network.proxy.default_pac_script_socks_version": (5, "5"),
        "network.proxy.socks5_remote_dns": (True, "true"),
        "network.proxy.socks_remote_dns": (True, "true"),
        "browser.tabs.unloadOnLowMemory": (False, "false"),
    }
    existing_ints: Dict[str, int] = {}
    existing_exact: Dict[str, Any] = {}
    kept_lines: List[str] = []

    pref_re = re.compile(r'^\s*user_pref\(\s*"([^"]+)"\s*,\s*([^)]+?)\s*\)\s*;\s*$')
    for ln in raw_text.splitlines():
        m = pref_re.match(ln)
        if m:
            pk, pv = m.group(1), m.group(2).strip()
            if pk in target_min_ints:
                try:
                    val_i = int(pv)
                    existing_ints[pk] = max(existing_ints.get(pk, val_i), val_i)
                    continue
                except ValueError:
                    continue
            elif pk in target_exact_vals:
                exp_py, _ = target_exact_vals[pk]
                if isinstance(exp_py, bool):
                    if pv.lower() in ("true", "false"):
                        existing_exact[pk] = (pv.lower() == "true")
                else:
                    try:
                        existing_exact[pk] = int(pv)
                    except ValueError:
                        existing_exact[pk] = pv
                continue
        kept_lines.append(ln)

    desired_proxy = max(existing_ints.get("network.http.max-persistent-connections-per-proxy", 0), 256)
    desired_urgent = max(existing_ints.get("network.http.max-urgent-start-excessive-connections-per-host", 0), 12)
    already_optimal = (
        existing_ints.get("network.http.max-persistent-connections-per-proxy") == desired_proxy
        and existing_ints.get("network.http.max-urgent-start-excessive-connections-per-host") == desired_urgent
        and all(existing_exact.get(k) == v[0] for k, v in target_exact_vals.items())
    )
    if already_optimal:
        return False
    if dry_run:
        return True

    kept_lines.append(f'user_pref("network.http.max-persistent-connections-per-proxy", {desired_proxy});')
    kept_lines.append(f'user_pref("network.http.max-urgent-start-excessive-connections-per-host", {desired_urgent});')
    for pk, (_, pv_lit) in target_exact_vals.items():
        kept_lines.append(f'user_pref("{pk}", {pv_lit});')
    tmp_pf = zen_profile_dir / f".prefs.js.proxy-tmp-{os.getpid()}"
    tmp_pf.write_text("\n".join(kept_lines) + "\n", encoding="utf-8")
    if os.name != "nt":
        tmp_pf.chmod(0o600)
    os.replace(tmp_pf, prefs_p)
    return True


def ensure_gecko_discord_persistent_permissions(zen_profile_dir: Path, *, dry_run: bool = False) -> bool:
    """Grant `persistent-storage` and `cookie` ALLOW (`permission = 1`) for migrated Discord origins
    in Gecko's `permissions.sqlite` (`moz_perms`) so background tab pressure or QuotaManager eviction
    never drops Discord's session storage (`zen-browser/desktop#7212`)."""
    default_root = zen_profile_dir / "storage" / "default"
    if not default_root.is_dir():
        return False
    discord_origins: List[str] = []
    seen_origs: Set[str] = set()
    for d_host in _DISCORD_WEB_HOSTS:
        dir_prefix = f"https+++{d_host}"
        try:
            matched_dirs = [
                p for p in default_root.iterdir()
                if p.is_dir() and (p.name == dir_prefix or p.name.startswith(dir_prefix + "^"))
            ]
        except OSError:
            matched_dirs = []
        for md in sorted(matched_dirs, key=lambda x: x.name):
            parsed_md = _parse_gecko_storage_origin_dir_name(md.name)
            if parsed_md is None:
                continue
            p_url, p_cid = parsed_md
            full_perm_orig = f"{p_url}^userContextId={p_cid}" if p_cid > 0 else p_url
            if full_perm_orig not in seen_origs:
                seen_origs.add(full_perm_orig)
                discord_origins.append(full_perm_orig)
    if not discord_origins:
        return False

    perm_db = zen_profile_dir / "permissions.sqlite"
    desired_types = ("persistent-storage", "cookie")
    if dry_run:
        if not perm_db.is_file():
            return True
        try:
            with SQLiteSnapshot(perm_db, prefix="c2f-perm-") as snap:
                conn = SQLiteSnapshot.connect_readonly(snap)
                try:
                    for orig in discord_origins:
                        for ptype in desired_types:
                            row = conn.execute(
                                "SELECT permission FROM moz_perms WHERE origin = ? AND type = ? LIMIT 1",
                                (orig, ptype),
                            ).fetchone()
                            if not row or int(row[0] or 0) != 1:
                                return True
                finally:
                    conn.close()
        except Exception:
            return True
        return False

    now_ms = int(time.time() * 1000)
    changed = False
    conn = sqlite3.connect(str(perm_db), timeout=15.0)
    try:
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS moz_perms (
                id INTEGER PRIMARY KEY,
                origin TEXT,
                type TEXT,
                permission INTEGER,
                expireType INTEGER,
                expireTime INTEGER,
                modificationTime INTEGER
            )
            """
        )
        ver_row = conn.execute("PRAGMA user_version").fetchone()
        if not ver_row or int(ver_row[0] or 0) == 0:
            conn.execute("PRAGMA user_version = 13")
        for orig in discord_origins:
            for ptype in desired_types:
                row = conn.execute(
                    "SELECT id, permission, expireType FROM moz_perms WHERE origin = ? AND type = ? LIMIT 1",
                    (orig, ptype),
                ).fetchone()
                if row is None:
                    conn.execute(
                        "INSERT INTO moz_perms (origin, type, permission, expireType, expireTime, modificationTime) VALUES (?, ?, 1, 0, 0, ?)",
                        (orig, ptype, now_ms),
                    )
                    changed = True
                elif int(row[1] or 0) != 1 or int(row[2] or 0) != 0:
                    conn.execute(
                        "UPDATE moz_perms SET permission = 1, expireType = 0, expireTime = 0, modificationTime = ? WHERE id = ?",
                        (now_ms, int(row[0])),
                    )
                    changed = True
        if changed:
            conn.commit()
            try:
                conn.execute("PRAGMA wal_checkpoint(TRUNCATE)")
            except sqlite3.Error:
                pass
    finally:
        conn.close()
    if changed and os.name != "nt" and perm_db.is_file():
        perm_db.chmod(0o600)
    return changed


def _sanitize_gecko_session_entry_dict(entry: Dict[str, Any]) -> Dict[str, Any]:
    raw_tp = entry.get("triggeringPrincipal_base64")
    if not isinstance(raw_tp, str) or not raw_tp.strip() or raw_tp.lstrip().startswith("{"):
        raw_tp = "eyIzIjp7fX0="
    clean: Dict[str, Any] = {
        "url": entry.get("url", ""),
        "title": entry.get("title", entry.get("url", "")),
        "cacheKey": 0,
        "triggeringPrincipal_base64": raw_tp,
    }
    if "persist" in entry:
        clean["persist"] = entry["persist"]
    if "hasUserInteraction" in entry:
        clean["hasUserInteraction"] = entry["hasUserInteraction"]
    return clean


def sanitize_gecko_sessionstore_for_domains(
    zen_profile_dir: Path,
    target_base_domains: Optional[Set[str]] = None,
    *,
    exclude_base_domains: Optional[Set[str]] = None,
    dry_run: bool = False,
) -> int:
    """Sanitize stale tab-level `sessionStorage` (`storage`), `cacheKey`, `csp`, `wireframe`, and
    `structuredCloneState` inside `zen-sessions.jsonlz4`, `sessionstore.jsonlz4`, and
    `sessionstore-backups/recovery*.jsonlz4` for migrated domains while preserving 100% of Zen
    workspace/pinned/sync metadata (`zenWorkspace`, `pinned`, `zenEssential`, `zenSyncId`, `groupId`)."""
    excluded_bds: Set[str] = {strip_brackets_and_dots(x).lower() for x in (exclude_base_domains or ()) if x}
    expanded_domains: Optional[Set[str]] = None
    if target_base_domains is not None:
        expanded_domains = set()
        for raw_bd in target_base_domains:
            bd = strip_brackets_and_dots(raw_bd).lower()
            if not bd or bd in excluded_bds:
                continue
            expanded_domains.add(bd)
            t1, _ = get_sso_companion_domains(bd)
            for peer in t1:
                if peer.lower() not in excluded_bds:
                    expanded_domains.add(peer.lower())
        if not expanded_domains:
            return 0

    def _matches_url(u: Any) -> bool:
        if not isinstance(u, str) or not u.startswith(("http://", "https://")):
            return False
        host = (urllib.parse.urlsplit(u).hostname or "").lower()
        bd = compute_base_domain(host)
        if bd and bd in excluded_bds:
            return False
        if expanded_domains is None:
            return True
        return bool(bd and bd in expanded_domains)

    def _sanitize_tab(tab: Any) -> bool:
        if not isinstance(tab, dict):
            return False
        entries = tab.get("entries")
        if not isinstance(entries, list) or not entries:
            return False
        try:
            raw_t_idx = int(tab.get("index", 1) or 1)
        except (TypeError, ValueError):
            raw_t_idx = 1
        idx = max(0, min(raw_t_idx - 1, len(entries) - 1))
        cur_entry = entries[idx] if isinstance(entries[idx], dict) else {}
        cur_matches = bool(_matches_url(cur_entry.get("url")))
        if not cur_matches and not any(
            isinstance(e, dict) and _matches_url(e.get("url")) for e in entries
        ):
            return False

        if cur_matches:
            new_entries = []
            new_index = 1
            for e_idx, e_item in enumerate(entries):
                if e_idx == idx:
                    new_entries.append(_sanitize_gecko_session_entry_dict(cur_entry))
                    new_index = len(new_entries)
                elif not (isinstance(e_item, dict) and _matches_url(e_item.get("url"))):
                    new_entries.append(e_item)
            drop_tab_transient = True
        else:
            new_entries = []
            new_index = 1
            for e_idx, e_item in enumerate(entries):
                if e_idx == idx:
                    new_entries.append(e_item)
                    new_index = len(new_entries)
                elif not (isinstance(e_item, dict) and _matches_url(e_item.get("url"))):
                    new_entries.append(e_item)
            drop_tab_transient = False

        had_dirty_tab_fields = drop_tab_transient and any(
            k in tab for k in ("storage", "wireframe", "formdata", "scroll", "presState")
        )
        had_dirty_entry = (entries != new_entries) or (tab.get("index") != new_index)

        init_state = tab.get("_zenPinnedInitialState")
        had_dirty_init = False
        if isinstance(init_state, dict):
            if isinstance(init_state.get("entry"), dict) and _matches_url(init_state["entry"].get("url")):
                clean_init_e = _sanitize_gecko_session_entry_dict(init_state["entry"])
                if init_state["entry"] != clean_init_e:
                    had_dirty_init = True
                    if not dry_run:
                        init_state["entry"] = clean_init_e
            if isinstance(init_state.get("entries"), list) and init_state["entries"]:
                init_ents = init_state["entries"]
                if any(isinstance(e, dict) and _matches_url(e.get("url")) for e in init_ents):
                    try:
                        raw_i_idx = int(init_state.get("index", len(init_ents)) or len(init_ents))
                    except (TypeError, ValueError):
                        raw_i_idx = len(init_ents)
                    i_idx = max(0, min(raw_i_idx - 1, len(init_ents) - 1))
                    cur_ie = init_ents[i_idx] if isinstance(init_ents[i_idx], dict) else {}
                    if _matches_url(cur_ie.get("url")):
                        new_init_ents = [_sanitize_gecko_session_entry_dict(cur_ie)]
                        new_init_idx = 1
                        drop_init_transient = True
                    else:
                        new_init_ents = []
                        new_init_idx = 1
                        for ie_i, ie_obj in enumerate(init_ents):
                            if ie_i == i_idx:
                                new_init_ents.append(ie_obj)
                                new_init_idx = len(new_init_ents)
                            elif not (isinstance(ie_obj, dict) and _matches_url(ie_obj.get("url"))):
                                new_init_ents.append(ie_obj)
                        drop_init_transient = False
                    if (
                        init_ents != new_init_ents
                        or init_state.get("index") != new_init_idx
                        or (drop_init_transient and any(k in init_state for k in ("storage", "wireframe", "formdata", "scroll", "presState")))
                    ):
                        had_dirty_init = True
                        if not dry_run:
                            init_state["entries"] = new_init_ents
                            init_state["index"] = new_init_idx
                            if drop_init_transient:
                                for k_drop in ("storage", "wireframe", "formdata", "scroll", "presState"):
                                    init_state.pop(k_drop, None)

        if not (had_dirty_tab_fields or had_dirty_entry or had_dirty_init):
            return False
        if not dry_run:
            tab["entries"] = new_entries
            tab["index"] = new_index
            if drop_tab_transient:
                for k_drop in ("storage", "wireframe", "formdata", "scroll", "presState"):
                    tab.pop(k_drop, None)
        return True

    sanitized_tabs = 0
    candidate_paths: List[Path] = []
    for rel in (
        "zen-sessions.jsonlz4",
        "zen-sessions-backup/clean.jsonlz4",
        "sessionstore.jsonlz4",
        "sessionstore-backups/recovery.jsonlz4",
        "sessionstore-backups/recovery.baklz4",
        "sessionstore-backups/previous.jsonlz4",
    ):
        p_cand = zen_profile_dir / rel
        if p_cand.is_file():
            candidate_paths.append(p_cand)
    zsb_dir = zen_profile_dir / "zen-sessions-backup"
    if zsb_dir.is_dir():
        for zp_b in sorted(zsb_dir.glob("*.jsonlz4")):
            if zp_b not in candidate_paths and zp_b.is_file():
                candidate_paths.append(zp_b)

    for sp in candidate_paths:
        try:
            raw_json = decompress_mozlz4(sp.read_bytes())
            data = json.loads(raw_json.decode("utf-8"))
        except Exception:
            continue
        if not isinstance(data, dict):
            continue

        file_changed = 0
        for win in data.get("windows") or []:
            if isinstance(win, dict):
                for t in win.get("tabs") or []:
                    if _sanitize_tab(t):
                        file_changed += 1
        for t in data.get("tabs") or []:
            if _sanitize_tab(t):
                file_changed += 1

        if file_changed > 0:
            sanitized_tabs += file_changed
            if not dry_run:
                encoded_json = json.dumps(data, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
                compressed = compress_mozlz4_literals(encoded_json)
                # Self-verify round-trip before atomic replace
                if decompress_mozlz4(compressed) != encoded_json:
                    raise MigrationError(f"mozLz4 会话文件回写自检失败: {sp.name}", "verify_failed")
                tmp_sp = sp.parent / f".{sp.name}.tmp-{os.getpid()}"
                tmp_sp.write_bytes(compressed)
                if os.name != "nt":
                    tmp_sp.chmod(0o600)
                os.replace(tmp_sp, sp)

    return sanitized_tabs


def list_zen_backups(zen_profile: ZenProfileInfo) -> List[Path]:
    found: List[Path] = []
    for folder_name in ("c2f-session-backups", "arc2zen-cookie-backups"):
        b_root = zen_profile.path / folder_name
        if b_root.is_dir():
            found.extend(d for d in b_root.iterdir() if d.is_dir() and (d / "manifest.json").is_file())
    return sorted(found, key=lambda d: d.name, reverse=True)


def _resolve_safe_subpath(base_dir: Path, rel_path: str, *, err_label: str = "备份清单路径") -> Path:
    raw = str(rel_path or "").strip()
    if not raw or raw.startswith(("/", "\\")) or "\x00" in raw:
        raise MigrationError(f"{err_label}非法: {rel_path!r}", "backup_corrupt")
    rel_obj = Path(raw)
    if rel_obj.is_absolute() or any(part in ("..", ".", "") for part in rel_obj.parts):
        raise MigrationError(f"{err_label}包含越界路径段: {rel_path!r}", "backup_corrupt")
    base_res = base_dir.resolve()
    cur_chk = base_dir
    for part in rel_obj.parts[:-1]:
        cur_chk = cur_chk / part
        if cur_chk.is_symlink():
            raise MigrationError(f"{err_label}命中符号链接目录: {cur_chk}", "backup_corrupt")
    cand = base_dir / rel_obj
    if cand.is_symlink():
        raise MigrationError(f"{err_label}命中符号链接目标: {cand}", "backup_corrupt")
    cand_parent_res = cand.parent.resolve()
    if cand_parent_res != base_res and not cand_parent_res.is_relative_to(base_res):
        raise MigrationError(f"{err_label}逃逸目标根目录: {rel_path!r}", "backup_corrupt")
    return cand


def _atomic_restore_tree_with_perms(src_dir: Path, target_dir: Path) -> None:
    target_dir.parent.mkdir(parents=True, exist_ok=True)
    tmp_dir = target_dir.parent / f".{target_dir.name}.restore-{os.getpid()}"
    prev_dir = target_dir.parent / f".{target_dir.name}.prev-{os.getpid()}"
    for p_c in (tmp_dir, prev_dir):
        if p_c.exists():
            shutil.rmtree(p_c, ignore_errors=True)
    shutil.copytree(src_dir, tmp_dir, symlinks=False)
    if os.name != "nt":
        try:
            tmp_dir.chmod(0o700)
        except OSError:
            pass
        for rp, dns, fns in os.walk(tmp_dir):
            for dn in dns:
                try:
                    (Path(rp) / dn).chmod(0o700)
                except OSError:
                    pass
            for fn in fns:
                try:
                    (Path(rp) / fn).chmod(0o600)
                except OSError:
                    pass
    had_prev = False
    if target_dir.exists():
        os.replace(target_dir, prev_dir)
        had_prev = True
    try:
        os.replace(tmp_dir, target_dir)
    except Exception:
        if had_prev and prev_dir.exists() and not target_dir.exists():
            os.replace(prev_dir, target_dir)
        if tmp_dir.exists():
            shutil.rmtree(tmp_dir, ignore_errors=True)
        raise
    if had_prev and prev_dir.exists():
        shutil.rmtree(prev_dir, ignore_errors=True)


def rollback_zen_backup(
    zen_profile: ZenProfileInfo,
    backup_dir: Optional[Path] = None,
    quit_zen: bool = False,
    relaunch_zen: bool = True,
    launch_hint: Optional[str] = None,
) -> Path:
    spec = infer_gecko_browser_spec(zen_profile.path)
    was_running = False
    captured_hint = launch_hint
    if is_zen_running(zen_profile.path):
        if quit_zen:
            was_running = True
            captured_hint = quit_zen_gracefully(zen_profile.path) or captured_hint
        else:
            raise MigrationError(f"{spec.display_name} 正在运行！回滚前请先退出该浏览器（或附加 --quit-target）。", "zen_running")

    try:
        candidates = list_zen_backups(zen_profile)
        if backup_dir is None:
            if not candidates:
                raise MigrationError(f"在 {zen_profile.path} 下未找到任何可回滚的备份。", "backup_not_found")
            backup_dir = candidates[0]

        manifest_path = backup_dir / "manifest.json"
        if not manifest_path.is_file():
            raise MigrationError(f"无效的备份目录（缺少 manifest.json）: {backup_dir}", "backup_invalid")

        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        restored_names: Set[str] = set()
        for entry in manifest.get("files", []):
            rel = str(entry["name"])
            dst = _resolve_safe_subpath(zen_profile.path, rel)
            restored_names.add(rel)
            if entry.get("existed"):
                src = _resolve_safe_subpath(backup_dir, rel)
                if not src.is_file() or hashlib.sha256(src.read_bytes()).hexdigest() != entry.get("sha256"):
                    raise MigrationError(f"备份文件缺失或 SHA-256 校验失败: {src}", "backup_corrupt")
                dst.parent.mkdir(parents=True, exist_ok=True)
                tmp_dst = dst.parent / f".{dst.name}.restore-tmp"
                shutil.copy2(src, tmp_dst)
                if os.name != "nt":
                    tmp_dst.chmod(0o644 if rel.endswith(".xpi") else 0o600)
                os.replace(tmp_dst, dst)
            else:
                dst.unlink(missing_ok=True)
        for extra_shm in (
            "cookies.sqlite-shm", "cookies.sqlite-journal", "cookies.sqlite-wal",
            "storage.sqlite-shm", "storage.sqlite-journal", "storage.sqlite-wal",
            "permissions.sqlite-shm", "permissions.sqlite-journal", "permissions.sqlite-wal",
            "storage-sync-v2.sqlite-shm", "storage-sync-v2.sqlite-journal", "storage-sync-v2.sqlite-wal",
        ):
            if extra_shm not in restored_names:
                (zen_profile.path / extra_shm).unlink(missing_ok=True)
        if "extensions.json" in restored_names or "extension-preferences.json" in restored_names:
            _invalidate_gecko_webext_startup_caches(zen_profile.path)

        ls_records = manifest.get("ls_origins", [])
        if ls_records:
            ls_backup_root = backup_dir / "ls_origins"
            default_root = zen_profile.path / "storage" / "default"
            if any(r.get("existed") for r in ls_records):
                default_root.mkdir(parents=True, exist_ok=True)
            for rec in ls_records:
                dname = str(rec["dir_name"])
                target_dir = _resolve_safe_subpath(default_root, dname, err_label="Local Storage 备份目录")
                if rec.get("existed"):
                    src_dir = _resolve_safe_subpath(ls_backup_root, dname, err_label="Local Storage 备份源目录")
                    exp_files = rec.get("files") or {}
                    if not src_dir.is_dir() or not isinstance(exp_files, dict):
                        raise MigrationError(f"Local Storage 备份目录缺失: {src_dir}", "backup_corrupt")
                    for rel_p, exp_sha in exp_files.items():
                        sf = _resolve_safe_subpath(src_dir, str(rel_p), err_label="Local Storage 备份文件")
                        if not sf.is_file() or hashlib.sha256(sf.read_bytes()).hexdigest() != exp_sha:
                            raise MigrationError(f"Local Storage 备份文件校验失败: {sf}", "backup_corrupt")
                    _atomic_restore_tree_with_perms(src_dir, target_dir)
                else:
                    if target_dir.exists():
                        shutil.rmtree(target_dir)
        for empty_cand in (zen_profile.path / "extensions", zen_profile.path / "storage" / "default", zen_profile.path / "storage"):
            try:
                if empty_cand.is_dir():
                    empty_cand.rmdir()
            except OSError:
                pass
        _cleanup_dead_gecko_locks(zen_profile.path)
        clear_runtime_caches()
        return backup_dir
    finally:
        if was_running and relaunch_zen:
            relaunch_gecko_browser(spec, zen_profile.path, launch_hint=captured_hint)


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
    strip_waf_cookies: bool = True,
    strip_cross_engine_bound: bool = True,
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

        if (strip_waf_cookies and is_transient_waf_cookie(name_str)) or (
            strip_cross_engine_bound and is_cross_engine_bound_cookie(host_str, name_str)
        ):
            stats.skipped_waf += 1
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
            if exc.code.startswith("keychain_"):
                raise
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


def _extract_user_context_id_from_oa(oa: str) -> int:
    if not oa or "userContextId=" not in oa:
        return 0
    for part in oa.lstrip("^").split("&"):
        if part.startswith("userContextId="):
            try:
                return int(part.split("=", 1)[1])
            except ValueError:
                return 0
    return 0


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
    written_zen_ck_ts: Dict[Tuple[str, str, str, str], int] = {}
    existing_by_cohort: Dict[Tuple[int, str], Dict[Tuple[str, str, str, str], Tuple[int, int]]] = {}
    used_creation_times: Set[int] = set()

    for row_id, name, host, path, oa, existing_ts, c_time in cur.fetchall():
        k = (str(name), str(host), str(path), str(oa))
        r_tup = (int(row_id), int(existing_ts or 0))
        existing_map[k] = r_tup
        bd = compute_base_domain(str(host or ""))
        oa_s = str(oa or "")
        if bd and "privateBrowsingId=" not in oa_s and "firstPartyDomain=" not in oa_s:
            cid = _extract_user_context_id_from_oa(oa_s)
            if cid < 0x7FFFFFFF:
                existing_by_cohort.setdefault((cid, bd), {})[k] = r_tup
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

    incoming_cohort_max_ts: Dict[Tuple[int, str], int] = {}
    incoming_cohort_keys: Dict[Tuple[int, str], Set[Tuple[str, str, str, str]]] = {}
    def _cookie_cohort_key(c_obj: ConvertedCookie, st_obj: ProfileImportStats) -> Tuple[int, str]:
        oa_cid = _extract_user_context_id_from_oa(c_obj.origin_attributes)
        return (oa_cid if oa_cid > 0 else st_obj.user_context_id, c_obj.base_domain)

    for cookies, stats in batches:
        for c in cookies:
            ck = _cookie_cohort_key(c, stats)
            inc_ts = c.update_time_us if "updateTime" in col_set else c.creation_time_us
            if inc_ts > incoming_cohort_max_ts.get(ck, 0):
                incoming_cohort_max_ts[ck] = inc_ts
            incoming_cohort_keys.setdefault(ck, set()).add((c.name, c.host, c.path, c.origin_attributes))

    cohort_decision: Dict[Tuple[int, str], bool] = {}
    for ck, arc_max_ts in incoming_cohort_max_ts.items():
        if conflict_policy == "overwrite":
            cohort_decision[ck] = True
        elif conflict_policy == "newer":
            z_cohort = existing_by_cohort.get(ck)
            if not z_cohort:
                cohort_decision[ck] = True
            else:
                z_max_ts = max(v[1] for v in z_cohort.values())
                cohort_decision[ck] = arc_max_ts >= z_max_ts
        else:
            cohort_decision[ck] = False

    if write:
        conn.execute("BEGIN IMMEDIATE")

    try:
        purged_cohorts: Set[Tuple[int, str]] = set()
        for cookies, stats in batches:
            for c in cookies:
                ck = _cookie_cohort_key(c, stats)
                key = (c.name, c.host, c.path, c.origin_attributes)
                incoming_ts = c.update_time_us if "updateTime" in col_set else c.creation_time_us

                if conflict_policy in ("overwrite", "newer") and cohort_decision.get(ck, False) and ck not in purged_cohorts:
                    purged_cohorts.add(ck)
                    z_cohort = existing_by_cohort.get(ck, {})
                    keep_keys = incoming_cohort_keys.get(ck, set())
                    for zk, (z_rowid, _) in list(z_cohort.items()):
                        if zk not in keep_keys:
                            if write and z_rowid > 0:
                                cur.execute("DELETE FROM moz_cookies WHERE id = ?", (z_rowid,))
                            existing_map.pop(zk, None)
                            z_cohort.pop(zk, None)
                            stats.purged_stale += 1

                existing = existing_map.get(key)
                if existing is None:
                    if conflict_policy == "newer" and not cohort_decision.get(ck, True):
                        stats.skipped_existing += 1
                        continue
                    uniq_c_us = _allocate_unique_creation_time(c.creation_time_us)
                    if write:
                        cur.execute(insert_sql, _values_for_cookie(c, uniq_c_us))
                        new_id = int(cur.lastrowid or 0)
                    else:
                        new_id = -1
                    existing_map[key] = (new_id, incoming_ts)
                    written_zen_ck_ts[key] = incoming_ts
                    stats.added += 1
                    stats.domain_counts[c.base_domain] = stats.domain_counts.get(c.base_domain, 0) + 1
                else:
                    row_id, _ = existing
                    prev_w_ts = written_zen_ck_ts.get(key)
                    if (
                        conflict_policy == "skip"
                        or (conflict_policy == "newer" and prev_w_ts is None and not cohort_decision.get(ck, False))
                        or (conflict_policy == "newer" and prev_w_ts is not None and incoming_ts > 0 and prev_w_ts > incoming_ts)
                    ):
                        stats.skipped_existing += 1
                        continue
                    if write and row_id > 0:
                        full_vals = _values_for_cookie(c, c.creation_time_us)
                        upd_vals = [full_vals[col_index[mc]] for mc in mutable_cols] + [row_id]
                        cur.execute(update_sql, upd_vals)
                    existing_map[key] = (row_id, incoming_ts)
                    written_zen_ck_ts[key] = max(prev_w_ts or 0, incoming_ts)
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
        def _gecko_prof_rank(zp: ZenProfileInfo) -> Tuple[int, int, float]:
            locked = 1 if _is_gecko_profile_locked(zp.path) else 0
            is_def = 1 if zp.is_default else 0
            mt = 0.0
            for cand in (zp.path / "cookies.sqlite-wal", zp.cookies_db_path, zp.path / "prefs.js"):
                try:
                    mt = max(mt, cand.stat().st_mtime)
                except OSError:
                    pass
            return (locked, is_def, mt)

        return max(zen_profiles, key=_gecko_prof_rank)
    needle = selector.strip().lower()
    for p in zen_profiles:
        if needle in (p.name.lower(), p.path.name.lower(), str(p.path).lower()):
            return p
    for p in zen_profiles:
        if needle in p.name.lower() or needle in p.path.name.lower():
            return p
    avail = ", ".join(f"{p.name} ({p.path.name})" for p in zen_profiles)
    raise MigrationError(f"未找到匹配的 Zen Profile '{selector}'。可用列表: {avail}", "zen_profile_not_found")


def _run_chromium_to_gecko_migration(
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
    conflict_policy: str = "overwrite",
    include_cookies: bool = True,
    include_session: bool = False,
    include_local_storage: bool = True,
    include_extensions: bool = False,
    selected_extension_ids: Optional[Sequence[str]] = None,
    install_missing_extensions: bool = True,
    strip_waf_cookies: bool = True,
    auto_link_sso: bool = True,
    session_ttl_hours: float = 24.0,
    partitioned_mode: str = "convert",
    dry_run: bool = False,
    quit_zen: bool = False,
    relaunch_target: bool = True,
    open_target_after: bool = False,
    target_launch_hint: Optional[str] = None,
    target_reopen_url: Optional[str] = None,
    explicit_passphrase: Optional[str] = None,
) -> ImportRunReport:
    source_spec, arc_root = resolve_source_browser(arc_path)
    arc_profiles = discover_arc_profiles(arc_root)
    if arc_profile_filters:
        lowered = {f.strip().lower() for f in arc_profile_filters if f.strip()}
        arc_profiles = [p for p in arc_profiles if p.dir_name.lower() in lowered or p.display_name.lower() in lowered]
        if not arc_profiles:
            raise MigrationError("指定的 --arc-profile 未匹配到任何 Arc Profile。", "arc_profile_not_found")

    target_spec, zen_profiles = resolve_target_browser_profiles(zen_path)
    zen_prof = select_zen_profile(zen_profiles, zen_profile_selector)

    if auto_link_sso and domain_filters:
        domain_filters = expand_domain_filters_with_sso(domain_filters)

    allowed_bds: Optional[Set[str]] = None
    if selected_base_domains is not None:
        allowed_bds = {strip_brackets_and_dots(d) for d in selected_base_domains if strip_brackets_and_dots(d)}
        if not allowed_bds:
            if include_extensions and (selected_extension_ids is None or len(selected_extension_ids) > 0):
                include_cookies = False
                include_local_storage = False
            else:
                raise MigrationError("未勾选任何要导入的站点或拓展（请至少勾选 1 项）。", "empty_site_selection")

    if only_auth_sites or skip_tracker_domains:
        catalog = scan_site_catalog(arc_profiles, zen_prof)
        qualifying = {
            s.base_domain
            for s in catalog
            if (not only_auth_sites or s.has_auth_signal)
            and (not skip_tracker_domains or not s.is_tracker_domain)
        }
        allowed_bds = qualifying if allowed_bds is None else (allowed_bds & qualifying)

    if allowed_bds and auto_link_sso:
        sso_extra: Set[str] = set()
        for bd_item in list(allowed_bds):
            t1_peers, _ = get_sso_companion_domains(bd_item)
            sso_extra.update(t1_peers)
        allowed_bds.update(sso_extra)
    if allowed_bds is not None and exclude_domain_filters:
        allowed_bds = {bd for bd in allowed_bds if domain_matches_filter(bd, (), exclude_domain_filters)}

    mappings = build_profile_mappings(
        arc_profiles,
        zen_prof,
        explicit_map=container_map,
        single_container=single_container,
        auto_create_containers=auto_create_containers,
    )
    mapping_by_dir = {m.arc_dir_name: m for m in mappings}

    if not dry_run and not quit_zen and is_zen_running(zen_prof.path):
        raise MigrationError(
            f"检测到 {target_spec.display_name} 正在运行！浏览器退出时会覆盖内存中的存储库。请先退出 {target_spec.display_name}，或添加 `--quit-target` 参数自动关闭并在完成后自动重启。",
            "zen_running",
        )

    user_data_dir = arc_root / "User Data" if (arc_root / "User Data").is_dir() else arc_root
    now_us = int(time.time() * 1_000_000)

    batches: List[Tuple[List[ConvertedCookie], ProfileImportStats]] = []
    ls_batches: List[Tuple[List[Tuple[GeckoOriginSpec, Dict[str, str], int]], ProfileImportStats]] = []
    fb_batches: List[Tuple[List[Tuple[GeckoOriginSpec, Dict[str, Dict[str, Any]], int]], ProfileImportStats]] = []
    touched_ls_dirs: List[str] = []
    waf_target_cohorts: Set[Tuple[int, str]] = set()

    if not include_cookies and not include_local_storage and not include_extensions:
        raise MigrationError("不能同时关闭 Cookie、Local Storage 与拓展迁移。", "bad_args")

    primary_kc = source_spec.keychain_services[0] if source_spec.keychain_services else ("Chrome Safe Storage", "Chrome")
    with EphemeralArcKeyVault(
        user_data_dir,
        keychain_service=primary_kc[0],
        keychain_account=primary_kc[1],
        explicit_passphrase=explicit_passphrase,
        keychain_candidates=source_spec.keychain_services,
    ) as vault:
        for arc_prof in arc_profiles:
            m = mapping_by_dir[arc_prof.dir_name]
            if include_cookies:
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
                    strip_waf_cookies=strip_waf_cookies,
                )
                for c in cookies:
                    waf_target_cohorts.add((m.user_context_id, c.base_domain))
            else:
                cookies = []
                st = ProfileImportStats(
                    arc_profile=arc_prof.dir_name,
                    arc_display_name=arc_prof.display_name,
                    user_context_id=m.user_context_id,
                    container_name=m.container_name,
                )
            if allowed_bds is not None:
                for bd_item in allowed_bds:
                    waf_target_cohorts.add((m.user_context_id, bd_item))
            batches.append((cookies, st))

            if include_local_storage:
                ls_map, ls_ts_map = read_arc_profile_local_storage(arc_prof.profile_dir, use_cache=False)
                prof_ls_entries: List[Tuple[GeckoOriginSpec, Dict[str, str], int]] = []
                for orig_url, kv in sorted(ls_map.items()):
                    ohost = (urllib.parse.urlsplit(orig_url).hostname or "").lower()
                    if not ohost:
                        continue
                    bd = compute_base_domain(ohost)
                    if allowed_bds is not None and bd not in allowed_bds:
                        continue
                    if not domain_matches_filter(ohost, domain_filters, exclude_domain_filters):
                        continue
                    spec = build_gecko_origin_spec(orig_url, m.user_context_id)
                    if spec is None:
                        continue
                    norm_kv = normalize_telegram_web_local_storage(orig_url, kv, st)
                    prof_ls_entries.append((spec, norm_kv, int(ls_ts_map.get(orig_url, 0))))
                    touched_ls_dirs.append(spec.dir_name)
                    if bd:
                        waf_target_cohorts.add((m.user_context_id, bd))
                ls_batches.append((prof_ls_entries, st))

                fb_map, fb_ts_map = read_arc_profile_firebase_auth(arc_prof.profile_dir, use_cache=False)
                prof_fb_entries: List[Tuple[GeckoOriginSpec, Dict[str, Dict[str, Any]], int]] = []
                for orig_url, fb_records in sorted(fb_map.items()):
                    ohost = (urllib.parse.urlsplit(orig_url).hostname or "").lower()
                    if not ohost:
                        continue
                    bd = compute_base_domain(ohost)
                    if allowed_bds is not None and bd not in allowed_bds:
                        continue
                    if not domain_matches_filter(ohost, domain_filters, exclude_domain_filters):
                        continue
                    spec = build_gecko_origin_spec(orig_url, m.user_context_id)
                    if spec is None:
                        continue
                    prof_fb_entries.append((spec, fb_records, int(fb_ts_map.get(orig_url, 0))))
                    touched_ls_dirs.append(spec.dir_name)
                    if bd:
                        waf_target_cohorts.add((m.user_context_id, bd))
                fb_batches.append((prof_fb_entries, st))

    backup_dir: Optional[Path] = None
    created_containers: List[ZenContainerInfo] = []
    was_running = False
    did_relaunch = False
    captured_hint = target_launch_hint
    write_ok = False

    if not dry_run and is_zen_running(zen_prof.path):
        if quit_zen:
            was_running = True
            captured_hint = quit_zen_gracefully(zen_prof.path) or captured_hint
        else:
            raise MigrationError(
                f"检测到 {target_spec.display_name} 正在运行！请先退出 {target_spec.display_name}，或开启自动关闭并重启后再导入。",
                "zen_running",
            )

    ext_plan_dirs: List[str] = []
    ext_plan_xpis: List[str] = []
    src_ep_for_ext: Optional[ResolvedEndpoint] = None
    if include_extensions:
        src_ep_for_ext = ResolvedEndpoint(
            engine="chromium",
            browser_id=source_spec.browser_id,
            display_name=source_spec.display_name,
            root_path=arc_root,
            chromium_spec=source_spec,
            chromium_profiles=list(arc_profiles),
        )
        ext_plan_dirs, ext_plan_xpis = plan_gecko_extension_backup_targets(
            src_ep_for_ext,
            zen_prof,
            source_profile_filters=arc_profile_filters,
            selected_extension_ids=selected_extension_ids,
        )
        touched_ls_dirs.extend(ext_plan_dirs)

    ext_results: List[Dict[str, Any]] = []
    try:
        if not dry_run:
            backup_dir = create_zen_backup(
                zen_prof,
                touched_ls_dir_names=touched_ls_dirs,
                include_extensions=include_extensions,
                touched_xpi_names=ext_plan_xpis,
            )
            if include_cookies or include_local_storage:
                created_containers = ensure_zen_containers_written(zen_prof.containers_path, mappings)

        preserved_disc_bds: Set[str] = set()
        if include_local_storage and ls_batches:
            preserved_disc_bds = apply_local_storage_to_zen(
                zen_prof,
                ls_batches,
                conflict_policy=conflict_policy,
                source_engine="chromium",
                now_us=now_us,
                dry_run=dry_run,
            )
        if include_local_storage and fb_batches:
            apply_firebase_idb_to_zen(
                zen_prof,
                fb_batches,
                conflict_policy=conflict_policy,
                now_us=now_us,
                dry_run=dry_run,
            )

        if include_cookies:
            eff_batches = _filter_preserved_cookie_batches(batches, preserved_disc_bds)
            schema_ver, verified_total = apply_cookies_to_zen(zen_prof, eff_batches, conflict_policy=conflict_policy, dry_run=dry_run)
        else:
            schema_ver, verified_total = zen_prof.schema_version, None

        if (strip_waf_cookies or ("discord.com" not in preserved_disc_bds)) and (include_cookies or include_local_storage) and (batches or ls_batches or fb_batches):
            if domain_filters and not waf_target_cohorts:
                active_cids = {0} | {int(st_b.user_context_id) for _, st_b in batches if 0 <= int(st_b.user_context_id) < 0x7FFFFFFF}
                for raw_df in expand_domain_filters_with_sso(domain_filters):
                    bd_df = compute_base_domain(raw_df.lstrip("*."))
                    if bd_df and domain_matches_filter(bd_df, (), exclude_domain_filters):
                        for ac_id in active_cids:
                            waf_target_cohorts.add((ac_id, bd_df))
            if exclude_domain_filters:
                waf_target_cohorts = {(c_i, bd_i) for c_i, bd_i in waf_target_cohorts if domain_matches_filter(bd_i, (), exclude_domain_filters)}
            cohorts_filter = waf_target_cohorts if (allowed_bds is not None or domain_filters or exclude_domain_filters) else None
            if strip_waf_cookies:
                purged_waf_cnt = purge_zen_waf_cookies(
                    zen_prof,
                    target_cohorts=cohorts_filter,
                    exclude_domain_filters=exclude_domain_filters,
                    purge_cross_engine_dbind=("discord.com" not in preserved_disc_bds),
                    dry_run=dry_run,
                )
            elif "discord.com" not in preserved_disc_bds:
                disc_only_cohorts = {(cid, "discord.com") for cid, bd in (cohorts_filter or {(0, "discord.com")}) if bd == "discord.com"}
                purged_waf_cnt = (
                    purge_zen_waf_cookies(
                        zen_prof,
                        target_cohorts=disc_only_cohorts if cohorts_filter is not None else {(0, "discord.com")},
                        purge_cross_engine_dbind=True,
                        dry_run=dry_run,
                    )
                    if (cohorts_filter is None or disc_only_cohorts)
                    else 0
                )
            else:
                purged_waf_cnt = 0
            if purged_waf_cnt > 0:
                if batches:
                    batches[0][1].purged_waf += purged_waf_cnt
                if not dry_run and zen_prof.cookies_db_path.is_file():
                    c_chk = sqlite3.connect(str(zen_prof.cookies_db_path), timeout=10.0)
                    try:
                        verified_total = int(c_chk.execute("SELECT COUNT(*) FROM moz_cookies").fetchone()[0])
                    finally:
                        c_chk.close()

        if not dry_run and (include_cookies or include_local_storage):
            cache_bds: Optional[Set[str]] = (
                {bd for _, bd in waf_target_cohorts if bd}
                if (allowed_bds is not None or domain_filters or exclude_domain_filters)
                else None
            )
            eff_excl_bds = preserved_disc_bds | {compute_base_domain(d.lstrip("*.")) for d in exclude_domain_filters if compute_base_domain(d.lstrip("*."))}
            purge_gecko_http_cache2(zen_prof.path, target_base_domains=cache_bds, exclude_base_domains=eff_excl_bds, dry_run=False)
            sanitize_gecko_sessionstore_for_domains(
                zen_prof.path,
                target_base_domains=cache_bds,
                exclude_base_domains=eff_excl_bds,
                dry_run=False,
            )
            ensure_gecko_proxy_websocket_prefs(zen_prof.path, dry_run=False)
            ensure_gecko_discord_persistent_permissions(zen_prof.path, dry_run=False)
        if include_extensions and batches:
            ext_results = apply_extensions_to_gecko(
                src_ep_for_ext,
                zen_prof,
                batches[0][1],
                source_profile_filters=arc_profile_filters,
                bundle_data=None,
                selected_extension_ids=selected_extension_ids,
                install_missing=install_missing_extensions,
                conflict_policy=conflict_policy,
                now_us=now_us,
                dry_run=dry_run,
                backup_dir=backup_dir,
            )
        write_ok = not dry_run
    except Exception:
        if not dry_run and backup_dir is not None and not write_ok:
            try:
                rollback_zen_backup(
                    zen_prof,
                    backup_dir=backup_dir,
                    quit_zen=False,
                    relaunch_zen=False,
                )
            except Exception:
                pass
        raise
    finally:
        if not dry_run:
            clear_runtime_caches()
        if not dry_run and ((was_running and relaunch_target) or (write_ok and open_target_after)):
            did_relaunch = relaunch_gecko_browser(target_spec, zen_prof.path, launch_hint=captured_hint, reopen_url=target_reopen_url)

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
        target_was_running=was_running,
        target_relaunched=did_relaunch,
        extension_results=ext_results,
    )


# --- BEGIN V2.1.0 UNIVERSAL 2x2 ENGINE MATRIX & SESSION BUNDLE EXTENSION ---

# Castagnoli CRC32C table (reflected polynomial 0x82F63B78) for C++ LevelDB log/MANIFEST framing
_CRC32C_TABLE: Tuple[int, ...] = tuple(
    (lambda i: (
        lambda c: [
            c := ((c >> 1) ^ 0x82F63B78 if (c & 1) else (c >> 1))
            for _ in range(8)
        ][-1]
    )(i))(idx)
    for idx in range(256)
)


def leveldb_masked_crc32c(data: bytes) -> int:
    crc = 0xFFFFFFFF
    tbl = _CRC32C_TABLE
    for b in data:
        crc = tbl[(crc ^ b) & 0xFF] ^ (crc >> 8)
    crc ^= 0xFFFFFFFF
    return ((((crc >> 15) | (crc << 17)) & 0xFFFFFFFF) + 0xA282EAD8) & 0xFFFFFFFF


def write_leveldb_log_blocks(records: Sequence[bytes]) -> bytes:
    """Frame logical LevelDB records into 32,768-byte blocks with masked CRC32C headers (db/log_writer.cc)."""
    k_block_size = 32768
    k_header_size = 7
    out = bytearray()
    block_offset = 0

    for rec in records:
        ptr = 0
        leftover = len(rec)
        begin = True
        while True:
            avail = k_block_size - block_offset
            if avail < k_header_size:
                if avail > 0:
                    out.extend(b"\x00" * avail)
                block_offset = 0
                avail = k_block_size
            max_frag = avail - k_header_size
            frag_len = leftover if leftover <= max_frag else max_frag
            end = (frag_len == leftover)
            if begin and end:
                rtype = 1  # FULL
            elif begin:
                rtype = 2  # FIRST
            elif end:
                rtype = 4  # LAST
            else:
                rtype = 3  # MIDDLE
            frag = rec[ptr : ptr + frag_len]
            crc = leveldb_masked_crc32c(bytes([rtype]) + frag)
            out.extend(struct.pack("<IHB", crc, frag_len, rtype))
            out.extend(frag)
            block_offset += k_header_size + frag_len
            ptr += frag_len
            leftover -= frag_len
            begin = False
            if leftover == 0:
                break
    return bytes(out)


def build_leveldb_manifest_bytes(
    comparator_name: str = "leveldb.BytewiseComparator",
    log_num: int = 3,
    next_file_num: int = 4,
    last_seq: int = 0,
) -> bytes:
    comp_b = comparator_name.encode("utf-8")
    ve = bytearray()
    ve.append(1)  # kComparator
    ve.extend(_encode_varint(len(comp_b)))
    ve.extend(comp_b)
    ve.append(2)  # kLogNumber
    ve.extend(_encode_varint(log_num))
    ve.append(3)  # kNextFileNumber
    ve.extend(_encode_varint(next_file_num))
    ve.append(4)  # kLastSequence
    ve.extend(_encode_varint(last_seq))
    return write_leveldb_log_blocks([bytes(ve)])


def build_leveldb_write_batches(
    entries: Sequence[Tuple[bytes, Optional[bytes]]],
    start_seq: int = 1,
    batch_size: int = 250,
) -> Tuple[bytes, int]:
    """Encode `(ukey, val_or_None_for_delete)` pairs into chunked LevelDB WAL WriteBatch log blocks."""
    records: List[bytes] = []
    seq = start_seq
    for idx in range(0, len(entries), batch_size):
        chunk = entries[idx : idx + batch_size]
        wb = bytearray(struct.pack("<QI", seq, len(chunk)))
        for uk, uv in chunk:
            if uv is None:
                wb.append(0)  # kTypeDeletion
                wb.extend(_encode_varint(len(uk)))
                wb.extend(uk)
            else:
                wb.append(1)  # kTypeValue
                wb.extend(_encode_varint(len(uk)))
                wb.extend(uk)
                wb.extend(_encode_varint(len(uv)))
                wb.extend(uv)
        records.append(bytes(wb))
        seq += len(chunk)
    return write_leveldb_log_blocks(records), (seq - 1 if seq > start_seq else 0)


def encode_chromium_domstorage_string(s: str) -> bytes:
    try:
        return b"\x01" + s.encode("latin-1")
    except UnicodeEncodeError:
        return b"\x00" + s.encode("utf-16-le", errors="surrogatepass")


def _read_all_leveldb_live_entries(leveldb_dir: Path) -> Dict[bytes, bytes]:
    """Read 100% of live LevelDB keys (including VERSION, METAACCESS:*, chrome-extension://*, web origins)."""
    if not leveldb_dir.is_dir():
        return {}
    tmp_dir = Path(tempfile.mkdtemp(prefix="c2f-ldb-full-"))
    if os.name != "nt":
        tmp_dir.chmod(0o700)
    try:
        for entry in leveldb_dir.iterdir():
            if entry.is_file() and entry.name != "LOCK":
                shutil.copyfile(entry, tmp_dir / entry.name)
        active_info = _resolve_leveldb_active_files(tmp_dir)
        all_span = ((b"", None),)
        best: Dict[bytes, Tuple[int, int, bytes]] = {}
        for fn in sorted(os.listdir(tmp_dir)):
            fp = tmp_dir / fn
            if fn.endswith((".ldb", ".sst")):
                stem = fn.rsplit(".", 1)[0]
                if active_info is not None and stem.isdigit() and int(stem) not in active_info[0]:
                    continue
                recs = _iter_sstable_records(fp.read_bytes(), all_span)
            elif fn.endswith(".log"):
                stem = fn.rsplit(".", 1)[0]
                if active_info is not None and stem.isdigit():
                    fnum = int(stem)
                    min_log = min(active_info[1]) if active_info[1] else 0
                    if fnum < min_log and fnum not in active_info[1]:
                        continue
                recs = _iter_wal_records(fp.read_bytes())
            else:
                continue
            for seq, vt, uk, uv in recs:
                prev = best.get(uk)
                if prev is None or (seq, vt) >= (prev[0], prev[1]):
                    best[uk] = (seq, vt, uv)
        return {uk: uv for uk, (_, vt, uv) in best.items() if vt == 1}
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)


def add_pkcs7_padding(data: bytes) -> bytes:
    pad_len = 16 - (len(data) % 16)
    return data + bytes([pad_len]) * pad_len


def _build_macos_commoncrypto_cbc_encryptor() -> Optional[Callable[[bytes, bytes, bytes], Optional[bytes]]]:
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

    def _encrypt(key: bytes, iv: bytes, plaintext: bytes) -> Optional[bytes]:
        padded = add_pkcs7_padding(plaintext)
        key_buf = ctypes.create_string_buffer(key, len(key))
        iv_buf = ctypes.create_string_buffer(iv, len(iv))
        in_buf = ctypes.create_string_buffer(padded, len(padded))
        out_buf = ctypes.create_string_buffer(len(padded))
        moved = ctypes.c_size_t(0)
        status = cc_crypt(
            0, 0, 0,
            ctypes.cast(key_buf, ctypes.c_void_p), len(key),
            ctypes.cast(iv_buf, ctypes.c_void_p),
            ctypes.cast(in_buf, ctypes.c_void_p), len(padded),
            ctypes.cast(out_buf, ctypes.c_void_p), len(padded),
            ctypes.byref(moved),
        )
        if status != 0 or moved.value != len(padded):
            return None
        return out_buf.raw[: moved.value]

    return _encrypt


def _build_cryptography_encryptor() -> Tuple[
    Optional[Callable[[bytes, bytes, bytes], Optional[bytes]]],
    Optional[Callable[[bytes, bytes, bytes], Optional[bytes]]],
]:
    try:
        from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
        from cryptography.hazmat.primitives.ciphers.aead import AESGCM
    except ImportError:
        return None, None

    def _cbc_enc(key: bytes, iv: bytes, plaintext: bytes) -> Optional[bytes]:
        try:
            padded = add_pkcs7_padding(plaintext)
            enc = Cipher(algorithms.AES(key), modes.CBC(iv)).encryptor()
            return enc.update(padded) + enc.finalize()
        except Exception:
            return None

    def _gcm_enc(key: bytes, nonce: bytes, plaintext: bytes) -> Optional[bytes]:
        try:
            return AESGCM(key).encrypt(nonce, plaintext, None)
        except Exception:
            return None

    return _cbc_enc, _gcm_enc


def _openssl_cbc_encrypt(key: bytes, iv: bytes, plaintext: bytes) -> Optional[bytes]:
    if len(key) != 16 or len(iv) != 16:
        return None
    if sys.platform == "darwin":
        cc_enc = _build_macos_commoncrypto_cbc_encryptor()
        if cc_enc is not None:
            return cc_enc(key, iv, plaintext)
    padded = add_pkcs7_padding(plaintext)
    try:
        lib_name = ctypes.util.find_library("crypto") if sys.platform != "darwin" else None
        if lib_name:
            lib = ctypes.CDLL(lib_name)
            lib.EVP_CIPHER_CTX_new.restype = ctypes.c_void_p
            lib.EVP_CIPHER_CTX_free.argtypes = [ctypes.c_void_p]
            lib.EVP_aes_128_cbc.restype = ctypes.c_void_p
            lib.EVP_EncryptInit_ex.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p]
            lib.EVP_EncryptInit_ex.restype = ctypes.c_int
            lib.EVP_CIPHER_CTX_set_padding.argtypes = [ctypes.c_void_p, ctypes.c_int]
            lib.EVP_EncryptUpdate.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.POINTER(ctypes.c_int), ctypes.c_char_p, ctypes.c_int]
            lib.EVP_EncryptUpdate.restype = ctypes.c_int
            lib.EVP_EncryptFinal_ex.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.POINTER(ctypes.c_int)]
            lib.EVP_EncryptFinal_ex.restype = ctypes.c_int
            ctx = lib.EVP_CIPHER_CTX_new()
            if ctx:
                try:
                    if lib.EVP_EncryptInit_ex(ctx, lib.EVP_aes_128_cbc(), None, key, iv) == 1:
                        lib.EVP_CIPHER_CTX_set_padding(ctx, 0)
                        out_buf = ctypes.create_string_buffer(len(padded) + 16)
                        out_l1 = ctypes.c_int(0)
                        out_l2 = ctypes.c_int(0)
                        if (
                            lib.EVP_EncryptUpdate(ctx, out_buf, ctypes.byref(out_l1), padded, len(padded)) == 1
                            and lib.EVP_EncryptFinal_ex(ctx, ctypes.cast(ctypes.addressof(out_buf) + out_l1.value, ctypes.c_char_p), ctypes.byref(out_l2)) == 1
                        ):
                            ct_res = out_buf.raw[: out_l1.value + out_l2.value]
                            if len(ct_res) == len(padded):
                                return ct_res
                finally:
                    lib.EVP_CIPHER_CTX_free(ctx)
    except Exception:
        pass
    try:
        proc = subprocess.run(
            ["openssl", "enc", "-aes-128-cbc", "-e", "-K", key.hex(), "-iv", iv.hex(), "-nopad"],
            input=padded,
            capture_output=True,
            timeout=5,
        )
        if proc.returncode != 0 or len(proc.stdout) != len(padded):
            return None
        return proc.stdout
    except Exception:
        return None


_MACOS_CBC_ENCRYPT = _build_macos_commoncrypto_cbc_encryptor()
_PY_CBC_ENCRYPT, _PY_GCM_ENCRYPT = _build_cryptography_encryptor()
_DEFAULT_CBC_ENCRYPT = _MACOS_CBC_ENCRYPT or _PY_CBC_ENCRYPT or _openssl_cbc_encrypt


def encrypt_chromium_cookie_value(
    vault: EphemeralArcKeyVault,
    host_key: str,
    plain_value: str,
    db_version: int = 24,
) -> bytes:
    """Encode a record value into Chromium storage format with v24+ SHA-256 domain binding."""
    vault.unlock()
    val_bytes = plain_value.encode("utf-8")
    payload = (hashlib.sha256(host_key.encode("utf-8")).digest() + val_bytes) if db_version >= 24 else val_bytes

    if vault._win_gcm_key is not None and os.name == "nt" and vault.explicit_passphrase is None:
        if _PY_GCM_ENCRYPT is None:
            raise MigrationError("Windows AES-256-GCM 需要安装 `pip install cryptography`。", "crypto_unavailable")
        nonce = secrets.token_bytes(12)
        ct_and_tag = _PY_GCM_ENCRYPT(bytes(vault._win_gcm_key), nonce, payload)
        if ct_and_tag is None:
            raise MigrationError("Windows AES-256-GCM 存储写入失败。", "encrypt_failed")
        return b"v10" + nonce + ct_and_tag

    if vault._linux_v11_cbc_key is not None and sys.platform != "darwin" and os.name != "nt" and vault.explicit_passphrase is None:
        ct11 = _DEFAULT_CBC_ENCRYPT(bytes(vault._linux_v11_cbc_key), CHROME_CBC_IV, payload)
        if ct11 is None:
            raise MigrationError("目标存储字段编码失败。", "encrypt_failed")
        return b"v11" + ct11
    if vault._mac_cbc_key is None:
        raise MigrationError("未获取到目标 Chromium 浏览器的存储密钥。", "encrypt_failed")
    ct = _DEFAULT_CBC_ENCRYPT(bytes(vault._mac_cbc_key), CHROME_CBC_IV, payload)
    if ct is None:
        raise MigrationError("目标存储字段编码失败。", "encrypt_failed")
    return b"v10" + ct


def encode_blink_v8_firebase_value(obj: Any, record_version: int = 1) -> bytes:
    """Encode JSON-like Python object into Chromium IndexedDB record (`version` varint + Blink v21 + V8 v15)."""
    out = bytearray()
    out.extend(_encode_varint(record_version))
    out.extend(bytes.fromhex("ff15fe000000000000000000000000ff0f"))

    def _emit_str(s: str) -> None:
        try:
            b = s.encode("latin-1")
            out.append(ord('"'))
            out.extend(_encode_varint(len(b)))
            out.extend(b)
        except UnicodeEncodeError:
            b = s.encode("utf-16-le", errors="surrogatepass")
            out.append(ord("c"))
            out.extend(_encode_varint(len(b)))
            out.extend(b)

    active_v8_ids: Set[int] = set()

    def _emit(v: Any, depth: int = 0) -> None:
        if depth > 128:
            raise ValueError("Exceeded maximum V8 encoder nesting depth")
        if v is None:
            out.append(ord("0"))
        elif v is True:
            out.append(ord("T"))
        elif v is False:
            out.append(ord("F"))
        elif isinstance(v, int):
            if -1073741824 <= v <= 1073741823:
                zz = (v << 1) ^ (v >> 31)
                out.append(ord("I"))
                out.extend(_encode_varint(zz & 0xFFFFFFFF))
            else:
                out.append(ord("N"))
                out.extend(struct.pack("<d", float(v)))
        elif isinstance(v, float):
            out.append(ord("N"))
            out.extend(struct.pack("<d", v))
        elif isinstance(v, str):
            _emit_str(v)
        elif isinstance(v, (bytes, bytearray)):
            raw_ab_v = bytes(v)
            out.append(ord("B"))
            out.extend(_encode_varint(len(raw_ab_v)))
            out.extend(raw_ab_v)
        elif isinstance(v, (list, tuple)):
            oid = id(v)
            if oid in active_v8_ids:
                raise ValueError("Cyclic structure in V8 encoder")
            active_v8_ids.add(oid)
            try:
                out.append(ord("A"))
                out.extend(_encode_varint(len(v)))
                for item in v:
                    _emit(item, depth + 1)
                out.append(ord("$"))
                out.extend(_encode_varint(0))
                out.extend(_encode_varint(len(v)))
            finally:
                active_v8_ids.discard(oid)
        elif isinstance(v, dict):
            oid = id(v)
            if oid in active_v8_ids:
                raise ValueError("Cyclic structure in V8 encoder")
            active_v8_ids.add(oid)
            try:
                out.append(ord("o"))
                prop_cnt = 0
                for dk, dv in v.items():
                    _emit_str(str(dk))
                    _emit(dv, depth + 1)
                    prop_cnt += 1
                out.append(ord("{"))
                out.extend(_encode_varint(prop_cnt))
            finally:
                active_v8_ids.discard(oid)
        else:
            _emit_str(str(v))

    _emit(obj)
    return bytes(out)


def _decode_gecko_partition_key_to_top_site(oa: str, *, include_port: bool = True) -> str:
    if "partitionKey=" not in oa:
        return ""
    for part in oa.lstrip("^").split("&"):
        if part.startswith("partitionKey="):
            unq = urllib.parse.unquote(part.split("=", 1)[1]).strip()
            if unq.startswith("(") and unq.endswith(")"):
                items = [x.strip() for x in unq[1:-1].split(",") if x.strip()]
                if len(items) >= 2 and items[0] in ("http", "https"):
                    scheme_s = items[0]
                    host_s = items[1]
                    if "+" in host_s and not host_s.startswith("["):
                        host_s = f"[{host_s.replace('+', ':')}]"
                    elif "+" in host_s:
                        host_s = host_s.replace("+", ":")
                    if include_port and len(items) >= 3 and items[2].isdigit():
                        prt_i = int(items[2])
                        def_p = 443 if scheme_s == "https" else 80
                        if prt_i != def_p:
                            return f"{scheme_s}://{host_s}:{prt_i}"
                    return f"{scheme_s}://{host_s}"
    return ""


def _parse_gecko_storage_origin_dir_name(dir_name: str) -> Optional[Tuple[str, int]]:
    """Parse Gecko `storage/default/<dir_name>` -> `(canonical_origin_url, user_context_id)`."""
    if not (dir_name.startswith("http+++") or dir_name.startswith("https+++")):
        return None
    raw_part, _, attr_part = dir_name.partition("^")
    cid = _extract_user_context_id_from_oa("^" + attr_part) if attr_part else 0
    if (
        "partitionKey=" in attr_part
        or "privateBrowsingId=" in attr_part
        or "firstPartyDomain=" in attr_part
        or cid >= 0x7FFFFFFF
    ):
        return None
    scheme, _, host_port = raw_part.partition("+++")
    if not host_port:
        return None
    port_str = ""
    if host_port.startswith("[") and "]" in host_port:
        rb = host_port.index("]")
        host_clean = host_port[: rb + 1].replace("+", ":")
        rest = host_port[rb + 1 :]
        if rest.startswith("+") and rest[1:].isdigit():
            port_str = rest[1:]
    else:
        hp_parts = host_port.split("+", 1)
        host_clean = hp_parts[0]
        if len(hp_parts) == 2 and hp_parts[1].isdigit():
            port_str = hp_parts[1]
    raw_url = f"{scheme}://{host_clean}:{port_str}" if port_str else f"{scheme}://{host_clean}"
    norm = canonicalize_web_origin(raw_url)
    return (norm, cid) if norm else None


_GECKO_LS_CACHE: Dict[Tuple[str, int, int, int], Tuple[Dict[int, Dict[str, Dict[str, str]]], Dict[int, Dict[str, int]]]] = {}


def _read_gecko_lsng_rows_fast(ls_db: Path) -> List[Tuple[Any, Any, Any, Any]]:
    def _query(conn: sqlite3.Connection) -> List[Tuple[Any, Any, Any, Any]]:
        cols = {r[1] for r in conn.execute("PRAGMA table_info(data)").fetchall()}
        has_comp = "compression_type" in cols
        has_conv = "conversion_type" in cols
        sel_sql = (
            f"SELECT key, {'conversion_type' if has_conv else '1'}, "
            f"{'compression_type' if has_comp else '0'}, value FROM data"
        )
        return conn.execute(sel_sql).fetchall()

    try:
        uri = ls_db.resolve().as_uri() + "?mode=ro"
        conn_ro = sqlite3.connect(uri, uri=True, timeout=0.1)
        try:
            return _query(conn_ro)
        finally:
            conn_ro.close()
    except sqlite3.OperationalError:
        with SQLiteSnapshot(ls_db, prefix="c2f-gls-") as snap:
            conn_sn = SQLiteSnapshot.connect_readonly(snap)
            try:
                return _query(conn_sn)
            finally:
                conn_sn.close()


def read_gecko_profile_local_storage(
    zen_profile_dir: Path,
    *,
    use_cache: bool = True,
) -> Tuple[Dict[int, Dict[str, Dict[str, str]]], Dict[int, Dict[str, int]]]:
    """Read Gecko LSNG `storage/default/*/ls/data.sqlite` grouped by `userContextId`."""
    ls_by_cid: Dict[int, Dict[str, Dict[str, str]]] = {}
    ts_by_cid: Dict[int, Dict[str, int]] = {}
    default_root = zen_profile_dir / "storage" / "default"
    if not default_root.is_dir():
        return ls_by_cid, ts_by_cid

    entries_valid: List[Tuple[Path, str, int, Path, int]] = []
    max_mtime_ns = 0
    rolling_sig = 0
    for entry in sorted(default_root.iterdir(), key=lambda p: p.name):
        try:
            if not entry.is_dir():
                continue
        except OSError:
            continue
        parsed = _parse_gecko_storage_origin_dir_name(entry.name)
        if parsed is None:
            continue
        orig_url, cid = parsed
        ls_db = entry / "ls" / "data.sqlite"
        try:
            st_db = ls_db.stat()
        except OSError:
            continue
        db_mt_ns = st_db.st_mtime_ns
        db_sz = int(st_db.st_size)
        wal_p = entry / "ls" / "data.sqlite-wal"
        try:
            if wal_p.is_file():
                st_wal = wal_p.stat()
                db_mt_ns = max(db_mt_ns, st_wal.st_mtime_ns)
                db_sz += int(st_wal.st_size)
        except OSError:
            pass
        if db_mt_ns > max_mtime_ns:
            max_mtime_ns = db_mt_ns
        rolling_sig = ((rolling_sig * 1315423911) ^ hash((entry.name, db_sz, db_mt_ns))) & 0x7FFFFFFFFFFFFFFF
        entries_valid.append((entry, orig_url, cid, ls_db, int(st_db.st_mtime * 1_000_000)))

    cache_sig = (str(default_root.resolve()), len(entries_valid), max_mtime_ns, rolling_sig)
    if use_cache:
        with _CACHE_LOCK:
            cached_res = _GECKO_LS_CACHE.get(cache_sig)
        if cached_res is not None:
            return cached_res

    for entry, orig_url, cid, ls_db, db_ts_us in entries_valid:
        orig_ts = 0
        mv2 = entry / ".metadata-v2"
        if mv2.is_file():
            try:
                raw_mv2 = mv2.read_bytes()
                if len(raw_mv2) >= 8:
                    orig_ts = int(struct.unpack_from(">q", raw_mv2, 0)[0])
            except Exception:
                orig_ts = 0
        if orig_ts <= 0:
            orig_ts = db_ts_us

        kv: Dict[str, str] = {}
        try:
            for k_str, conv_t, comp_t, val_blob in _read_gecko_lsng_rows_fast(ls_db):
                if k_str is None:
                    continue
                raw_b = bytes(val_blob) if val_blob is not None else b""
                comp_i = int(comp_t or 0)
                if comp_i not in (0, 1):
                    continue
                if comp_i == 1 and raw_b:
                    raw_b = snappy_decompress(raw_b)
                if int(conv_t if conv_t is not None else 1) == 0:
                    v_str = raw_b.decode("utf-16-le", errors="surrogatepass")
                else:
                    try:
                        v_str = raw_b.decode("utf-8")
                    except UnicodeDecodeError:
                        v_str = raw_b.decode("latin-1")
                kv[str(k_str)] = v_str
        except Exception:
            continue

        if kv:
            ls_by_cid.setdefault(cid, {})[orig_url] = kv
            ts_by_cid.setdefault(cid, {})[orig_url] = orig_ts

    if use_cache:
        with _CACHE_LOCK:
            if len(_GECKO_LS_CACHE) >= 16:
                _GECKO_LS_CACHE.clear()
            _GECKO_LS_CACHE[cache_sig] = (ls_by_cid, ts_by_cid)
    return ls_by_cid, ts_by_cid


def read_gecko_profile_firebase_auth(
    zen_profile_dir: Path,
) -> Tuple[Dict[int, Dict[str, Dict[str, Dict[str, Any]]]], Dict[int, Dict[str, int]]]:
    """Read Gecko `firebaseLocalStorageDb` IndexedDB records grouped by `userContextId`."""
    fb_by_cid: Dict[int, Dict[str, Dict[str, Dict[str, Any]]]] = {}
    ts_by_cid: Dict[int, Dict[str, int]] = {}
    default_root = zen_profile_dir / "storage" / "default"
    if not default_root.is_dir():
        return fb_by_cid, ts_by_cid

    fb_sq_name = gecko_idb_sqlite_filename("firebaseLocalStorageDb")
    for entry in sorted(default_root.iterdir(), key=lambda p: p.name):
        try:
            if not entry.is_dir():
                continue
        except OSError:
            continue
        parsed = _parse_gecko_storage_origin_dir_name(entry.name)
        if parsed is None:
            continue
        orig_url, cid = parsed
        sq_path = entry / "idb" / fb_sq_name
        if not sq_path.is_file():
            continue

        recs: Dict[str, Dict[str, Any]] = {}
        try:
            with SQLiteSnapshot(sq_path, prefix="c2f-gidb-") as snap:
                conn = SQLiteSnapshot.connect_readonly(snap)
                try:
                    for _, data_blob in conn.execute("SELECT key, data FROM object_data").fetchall():
                        if not data_blob:
                            continue
                        try:
                            raw_db = bytes(data_blob)
                            sc_raw = raw_db if (len(raw_db) >= 8 and struct.unpack_from("<II", raw_db, 0)[1] == SCTAG_HEADER) else snappy_decompress(raw_db)
                            obj = decode_spidermonkey_structured_clone(sc_raw)
                            if isinstance(obj, dict) and "value" in obj:
                                fk = str(obj.get("fbase_key") or "")
                                if fk.startswith("firebase:authUser:"):
                                    recs[fk] = {"fbase_key": fk, "value": obj["value"]}
                        except Exception:
                            continue
                finally:
                    conn.close()
        except Exception:
            continue

        if recs:
            fb_by_cid.setdefault(cid, {})[orig_url] = recs
            try:
                ts_by_cid.setdefault(cid, {})[orig_url] = int(sq_path.stat().st_mtime * 1_000_000)
            except OSError:
                ts_by_cid.setdefault(cid, {})[orig_url] = int(time.time() * 1_000_000)

    return fb_by_cid, ts_by_cid


def _chromium_app_suffixes_for_id(bid: str) -> Tuple[str, ...]:
    table: Dict[str, Tuple[str, ...]] = {
        "arc": ("/Arc.app/Contents/MacOS/Arc",),
        "chrome": ("/Google Chrome.app/Contents/MacOS/Google Chrome",),
        "chrome-beta": ("/Google Chrome Beta.app/Contents/MacOS/Google Chrome Beta",),
        "chrome-canary": ("/Google Chrome Canary.app/Contents/MacOS/Google Chrome Canary",),
        "helium": ("/Helium.app/Contents/MacOS/Helium",),
        "ego-lite": ("/ego lite.app/Contents/MacOS/ego lite",),
        "ego": ("/ego.app/Contents/MacOS/ego",),
        "dia": ("/Dia.app/Contents/MacOS/Dia",),
        "comet": ("/Comet.app/Contents/MacOS/Comet",),
        "tabbit": ("/Tabbit.app/Contents/MacOS/Tabbit",),
        "brave": ("/Brave Browser.app/Contents/MacOS/Brave Browser",),
        "edge": ("/Microsoft Edge.app/Contents/MacOS/Microsoft Edge",),
        "vivaldi": ("/Vivaldi.app/Contents/MacOS/Vivaldi",),
        "opera": ("/Opera.app/Contents/MacOS/Opera",),
        "chromium": ("/Chromium.app/Contents/MacOS/Chromium",),
    }
    return table.get(bid, ())


CHROMIUM_BROWSER_SPECS = (
    ChromiumBrowserSpec(
        browser_id="arc",
        display_name="Arc",
        keychain_services=(("Arc Safe Storage", "Arc"),),
        darwin_rels=("Library/Application Support/Arc",),
        win_rels=("Arc",),
        linux_rels=(".config/arc", ".config/Arc"),
        supports_arc_sidebar=True,
    ),
    ChromiumBrowserSpec(
        browser_id="helium",
        display_name="Helium",
        keychain_services=(("Helium Storage Key", "Helium"), ("Helium Safe Storage", "Helium"), ("Chromium Safe Storage", "Chromium")),
        darwin_rels=("Library/Application Support/net.imput.helium",),
        win_rels=("Helium", "net.imput.helium"),
        linux_rels=(".config/net.imput.helium", ".config/helium"),
    ),
    ChromiumBrowserSpec(
        browser_id="ego-lite",
        display_name="ego lite",
        keychain_services=(("ego safe storage", "ego"), ("Ego Safe Storage", "Ego"), ("Chrome Safe Storage", "Chrome")),
        darwin_rels=("Library/Application Support/Citro Labs/ego lite",),
        win_rels=("Citro Labs/ego lite",),
        linux_rels=(".config/citro-labs/ego-lite", ".config/ego-lite"),
    ),
    ChromiumBrowserSpec(
        browser_id="ego",
        display_name="ego",
        keychain_services=(("ego safe storage", "ego"), ("Ego Safe Storage", "Ego"), ("Chrome Safe Storage", "Chrome")),
        darwin_rels=("Library/Application Support/Citro Labs/ego",),
        win_rels=("Citro Labs/ego",),
        linux_rels=(".config/citro-labs/ego", ".config/ego"),
    ),
    ChromiumBrowserSpec(
        browser_id="chrome",
        display_name="Google Chrome",
        keychain_services=(("Chrome Safe Storage", "Chrome"),),
        darwin_rels=("Library/Application Support/Google/Chrome",),
        win_rels=("Google/Chrome",),
        linux_rels=(".config/google-chrome", ".var/app/com.google.Chrome/config/google-chrome"),
    ),
    ChromiumBrowserSpec(
        browser_id="chrome-canary",
        display_name="Google Chrome Canary",
        keychain_services=(("Chrome Safe Storage", "Chrome"),),
        darwin_rels=("Library/Application Support/Google/Chrome Canary",),
        win_rels=("Google/Chrome SxS",),
        linux_rels=(".config/google-chrome-unstable",),
    ),
    ChromiumBrowserSpec(
        browser_id="chrome-beta",
        display_name="Google Chrome Beta",
        keychain_services=(("Chrome Safe Storage", "Chrome"),),
        darwin_rels=("Library/Application Support/Google/Chrome Beta",),
        win_rels=("Google/Chrome Beta",),
        linux_rels=(".config/google-chrome-beta",),
    ),
    ChromiumBrowserSpec(
        browser_id="dia",
        display_name="Dia",
        keychain_services=(("Dia Safe Storage", "Dia"), ("Arc Safe Storage", "Arc")),
        darwin_rels=("Library/Application Support/Dia",),
        win_rels=("Dia",),
        linux_rels=(".config/dia", ".config/Dia"),
    ),
    ChromiumBrowserSpec(
        browser_id="comet",
        display_name="Comet",
        keychain_services=(("Comet Safe Storage", "Comet"), ("Chrome Safe Storage", "Chrome")),
        darwin_rels=("Library/Application Support/Comet",),
        win_rels=("Comet",),
        linux_rels=(".config/comet",),
    ),
    ChromiumBrowserSpec(
        browser_id="tabbit",
        display_name="Tabbit",
        keychain_services=(("Tabbit Browser Safe Storage", "Tabbit Browser"), ("Tabbit Safe Storage", "Tabbit")),
        darwin_rels=("Library/Application Support/Tabbit",),
        win_rels=("Tabbit",),
        linux_rels=(".config/tabbit",),
    ),
    ChromiumBrowserSpec(
        browser_id="brave",
        display_name="Brave",
        keychain_services=(("Brave Safe Storage", "Brave"),),
        darwin_rels=("Library/Application Support/BraveSoftware/Brave-Browser",),
        win_rels=("BraveSoftware/Brave-Browser",),
        linux_rels=(".config/BraveSoftware/Brave-Browser", ".var/app/com.brave.Browser/config/BraveSoftware/Brave-Browser"),
    ),
    ChromiumBrowserSpec(
        browser_id="edge",
        display_name="Microsoft Edge",
        keychain_services=(("Microsoft Edge Safe Storage", "Microsoft Edge"),),
        darwin_rels=("Library/Application Support/Microsoft Edge",),
        win_rels=("Microsoft/Edge",),
        linux_rels=(".config/microsoft-edge", ".var/app/com.microsoft.Edge/config/microsoft-edge"),
    ),
    ChromiumBrowserSpec(
        browser_id="vivaldi",
        display_name="Vivaldi",
        keychain_services=(("Vivaldi Safe Storage", "Vivaldi"), ("Chrome Safe Storage", "Chrome")),
        darwin_rels=("Library/Application Support/Vivaldi",),
        win_rels=("Vivaldi",),
        linux_rels=(".config/vivaldi", ".var/app/com.vivaldi.Vivaldi/config/vivaldi"),
    ),
    ChromiumBrowserSpec(
        browser_id="opera",
        display_name="Opera",
        keychain_services=(("Opera Safe Storage", "Opera"), ("Chrome Safe Storage", "Chrome")),
        darwin_rels=("Library/Application Support/com.operasoftware.Opera",),
        win_rels=("Opera Software/Opera Stable",),
        linux_rels=(".config/opera",),
    ),
    ChromiumBrowserSpec(
        browser_id="chromium",
        display_name="Chromium",
        keychain_services=(("Chromium Safe Storage", "Chromium"),),
        darwin_rels=("Library/Application Support/Chromium",),
        win_rels=("Chromium",),
        linux_rels=(".config/chromium", "snap/chromium/common/chromium", ".var/app/org.chromium.Chromium/config/chromium"),
    ),
)

CHROMIUM_SPECS_BY_ID = {s.browser_id: s for s in CHROMIUM_BROWSER_SPECS}


def _is_singleton_lock_pid_valid(lock_target: str, spec: ChromiumBrowserSpec) -> Optional[int]:
    if "-" not in lock_target:
        return None
    host_part, pid_part = lock_target.rsplit("-", 1)
    if not pid_part.isdigit():
        return None
    pid_val = int(pid_part)
    if not _is_pid_alive_not_zombie(pid_val):
        return None
    if spec.browser_id == "custom":
        return pid_val
    try:
        import socket as _sock
        local_h = _sock.gethostname().lower()
        lh_stem = local_h.split(".", 1)[0]
        hp_low = host_part.lower()
        if hp_low and local_h and hp_low != local_h and hp_low.split(".", 1)[0] != lh_stem:
            return None
    except Exception:
        pass
    if os.name != "nt":
        try:
            pr = subprocess.run(["/bin/ps", "-p", str(pid_val), "-o", "comm="], capture_output=True, text=True, timeout=1.5)
            comm_low = (pr.stdout or "").strip().lower()
            if comm_low:
                sfxs = tuple(s.lower() for s in _chromium_app_suffixes_for_id(spec.browser_id))
                chr_tokens = ("chrom", "brave", "msedge", "edge", "vivaldi", "opera", "arc", "helium", "ego", "dia", "comet", "tabbit")
                if not (any(comm_low.endswith(s) for s in sfxs) or any(t in comm_low for t in chr_tokens)):
                    return None
        except Exception:
            pass
    return pid_val


def _cmdline_has_conflicting_user_data_dir(cmd_line: str, resolved_ud: Optional[Path]) -> bool:
    if resolved_ud is None or "--user-data-dir=" not in cmd_line:
        return False
    after = cmd_line.split("--user-data-dir=", 1)[1].lstrip()
    if not after:
        return False
    if after[0] in ('"', "'"):
        q = after[0]
        end_q = after.find(q, 1)
        raw_dir = after[1:end_q] if end_q > 1 else ""
    else:
        raw_dir = after.split(None, 1)[0]
    if not raw_dir:
        return False
    try:
        cand_ud = Path(raw_dir).expanduser().resolve()
        return cand_ud != resolved_ud
    except OSError:
        return False


def _find_chromium_main_pids(spec: ChromiumBrowserSpec, root_path: Optional[Path] = None) -> List[int]:
    pids: List[int] = []
    resolved_ud: Optional[Path] = None
    if root_path is not None:
        ud = root_path / "User Data" if (root_path / "User Data").is_dir() else root_path
        slock = ud / "SingletonLock"
        if slock.is_symlink():
            try:
                v_pid = _is_singleton_lock_pid_valid(os.readlink(slock), spec)
                if v_pid is not None:
                    pids.append(v_pid)
            except OSError:
                pass
        try:
            resolved_ud = ud.expanduser().resolve()
            known_roots = [c.expanduser().resolve() for c in _chromium_candidate_roots_for_spec(spec) if c.exists()]
            if known_roots and not any(resolved_ud == kr or kr in resolved_ud.parents for kr in known_roots):
                return pids
            if not known_roots and spec.browser_id == "custom":
                return pids
        except OSError:
            pass

    suffixes = _chromium_app_suffixes_for_id(spec.browser_id)
    if sys.platform == "darwin" and suffixes and not pids:
        try:
            res = subprocess.run(["ps", "-ax", "-o", "pid=,comm="], capture_output=True, text=True, timeout=3)
            if res.returncode == 0:
                for line in res.stdout.splitlines():
                    parts = line.strip().split(None, 1)
                    if len(parts) == 2 and any(parts[1].endswith(sfx) for sfx in suffixes):
                        p_int = int(parts[0])
                        if resolved_ud is not None:
                            c_r = subprocess.run(["/bin/ps", "-p", str(p_int), "-o", "command="], capture_output=True, text=True, timeout=1.5)
                            if _cmdline_has_conflicting_user_data_dir(c_r.stdout or "", resolved_ud):
                                continue
                        if p_int not in pids:
                            pids.append(p_int)
        except Exception:
            pass
    elif os.name == "nt" and not pids:
        win_proc_map = {
            "chrome": ("chrome.exe",),
            "chrome-beta": ("chrome.exe",),
            "chrome-canary": ("chrome.exe",),
            "edge": ("msedge.exe",),
            "brave": ("brave.exe",),
            "vivaldi": ("vivaldi.exe",),
            "opera": ("opera.exe",),
            "arc": ("Arc.exe",),
            "helium": ("helium.exe",),
            "ego-lite": ("ego-lite.exe",),
            "ego": ("ego.exe",),
            "dia": ("Dia.exe", "dia.exe"),
            "comet": ("Comet.exe", "comet.exe"),
            "tabbit": ("Tabbit.exe", "tabbit.exe"),
            "chromium": ("chromium.exe",),
        }
        for exe_n in win_proc_map.get(spec.browser_id, ()):
            try:
                tr = subprocess.run(["tasklist", "/FI", f"IMAGENAME eq {exe_n}", "/FO", "CSV", "/NH"], capture_output=True, text=True, timeout=3)
                for ln in (tr.stdout or "").splitlines():
                    cols = [c.strip('"') for c in ln.split(",")]
                    if len(cols) >= 2 and cols[0].lower() == exe_n.lower() and cols[1].isdigit():
                        pv = int(cols[1])
                        if pv not in pids:
                            pids.append(pv)
            except Exception:
                pass
    elif sys.platform.startswith("linux") and not pids:
        linux_proc_map = {
            "chrome": ("chrome", "google-chrome"),
            "chrome-beta": ("google-chrome-beta",),
            "chrome-canary": ("google-chrome-unstable",),
            "brave": ("brave", "brave-browser"),
            "edge": ("msedge", "microsoft-edge"),
            "vivaldi": ("vivaldi-bin", "vivaldi"),
            "opera": ("opera",),
            "helium": ("helium", "helium-browser"),
            "chromium": ("chromium", "chromium-browser"),
        }
        for comm_n in linux_proc_map.get(spec.browser_id, ()):
            try:
                pr = subprocess.run(["pgrep", "-x", comm_n], capture_output=True, text=True, timeout=2)
                for tok in (pr.stdout or "").split():
                    if tok.isdigit() and int(tok) not in pids:
                        pids.append(int(tok))
            except Exception:
                pass
    return pids


def is_chromium_running(root_or_profile_path: Path, spec: Optional[ChromiumBrowserSpec] = None) -> bool:
    eff_spec = spec or infer_chromium_browser_spec(root_or_profile_path)
    root_p = root_or_profile_path
    if (root_p / "Preferences").is_file() or (root_p / "Cookies").is_file() or (root_p / "Network").is_dir():
        root_p = root_p.parent
    return bool(_find_chromium_main_pids(eff_spec, root_p))


def _capture_running_chromium_launch_hint(spec: ChromiumBrowserSpec) -> Optional[str]:
    try:
        suffixes = _chromium_app_suffixes_for_id(spec.browser_id)
        if sys.platform == "darwin" and suffixes:
            res = subprocess.run(["ps", "-ax", "-o", "pid=,comm="], capture_output=True, text=True, timeout=3)
            if res.returncode == 0:
                for line in res.stdout.splitlines():
                    parts = line.strip().split(None, 1)
                    if len(parts) == 2 and any(parts[1].endswith(sfx) for sfx in suffixes):
                        bundle = _extract_outermost_macos_app_bundle(parts[1])
                        return str(bundle) if bundle else parts[1]
        elif os.name != "nt":
            for pid in _find_chromium_main_pids(spec):
                try:
                    exe_p = os.readlink(f"/proc/{pid}/exe")
                    if exe_p and Path(exe_p).is_file():
                        return exe_p
                except OSError:
                    continue
    except Exception:
        pass
    return None


def _cleanup_dead_chromium_locks(root_or_profile_path: Optional[Path]) -> None:
    if root_or_profile_path is None:
        return
    root_p = root_or_profile_path
    if (root_p / "Preferences").is_file() or (root_p / "Cookies").is_file() or (root_p / "Network").is_dir():
        root_p = root_p.parent
    ud = root_p / "User Data" if (root_p / "User Data").is_dir() else root_p
    if not ud.is_dir():
        return
    slock = ud / "SingletonLock"
    if slock.is_symlink():
        try:
            target = os.readlink(slock)
            if _is_singleton_lock_pid_valid(target, infer_chromium_browser_spec(root_p)) is not None:
                return
            if "-" in target:
                for sname in ("SingletonLock", "SingletonCookie", "SingletonSocket"):
                    (ud / sname).unlink(missing_ok=True)
        except OSError:
            pass


def _mark_chromium_clean_exit(root_path: Path) -> None:
    ud = root_path / "User Data" if (root_path / "User Data").is_dir() else root_path
    ls_path = ud / "Local State"
    if ls_path.is_file() and not ls_path.is_symlink():
        try:
            if ls_path.stat().st_size <= 16 * 1024 * 1024:
                ls_obj = json.loads(ls_path.read_text(encoding="utf-8"))
                stab = ls_obj.get("user_experience_metrics", {}).get("stability")
                if isinstance(stab, dict) and stab.get("exited_cleanly") is False:
                    stab["exited_cleanly"] = True
                    tmp_ls = ls_path.with_name(f".LocalState.tmp.{os.getpid()}")
                    tmp_ls.write_text(json.dumps(ls_obj, ensure_ascii=False), encoding="utf-8")
                    os.replace(tmp_ls, ls_path)
        except Exception:
            pass
    pdirs = [d for d in ([ud / "Default"] + sorted(ud.glob("Profile *"))) if d.is_dir()]
    for pd in pdirs:
        pref_p = pd / "Preferences"
        if not pref_p.is_file() or pref_p.is_symlink():
            continue
        try:
            if pref_p.stat().st_size > 16 * 1024 * 1024:
                continue
            pref_obj = json.loads(pref_p.read_text(encoding="utf-8"))
            prof_sec = pref_obj.get("profile")
            if isinstance(prof_sec, dict) and (
                prof_sec.get("exit_type") not in (None, "Normal")
                or prof_sec.get("exited_cleanly") is False
            ):
                prof_sec["exit_type"] = "Normal"
                prof_sec["exited_cleanly"] = True
                tmp_pf = pref_p.with_name(f".Preferences.tmp.{os.getpid()}")
                tmp_pf.write_text(json.dumps(pref_obj, ensure_ascii=False), encoding="utf-8")
                os.replace(tmp_pf, pref_p)
        except Exception:
            continue


def quit_chromium_gracefully(
    root_or_profile_path: Path,
    spec: Optional[ChromiumBrowserSpec] = None,
    timeout_sec: float = 12.0,
) -> Optional[str]:
    eff_spec = spec or infer_chromium_browser_spec(root_or_profile_path)
    root_p = root_or_profile_path
    if (root_p / "Preferences").is_file() or (root_p / "Cookies").is_file() or (root_p / "Network").is_dir():
        root_p = root_p.parent
    in_known_root = (
        eff_spec.browser_id != "custom"
        and _is_path_under_known_browser_roots("chromium", eff_spec.browser_id, root_p)
    )
    launch_hint = _capture_running_chromium_launch_hint(eff_spec) if in_known_root else None
    for pid in _find_chromium_main_pids(eff_spec, root_p):
        if os.name == "nt":
            try:
                subprocess.run(["taskkill", "/PID", str(pid)], capture_output=True, timeout=3)
                continue
            except Exception:
                pass
        try:
            os.kill(pid, signal.SIGTERM)
        except OSError:
            pass
    deadline = time.monotonic() + timeout_sec
    while time.monotonic() < deadline:
        if not is_chromium_running(root_p, eff_spec):
            _cleanup_dead_chromium_locks(root_p)
            _mark_chromium_clean_exit(root_p)
            clear_runtime_caches(running_only=True)
            return launch_hint
        time.sleep(0.35)
    raise MigrationError(f"等待 {eff_spec.display_name} 退出超时，请手动关闭该浏览器后重试。", "target_running")


def _is_path_under_known_browser_roots(engine: str, browser_id: str, target_path: Path) -> bool:
    try:
        resolved = target_path.expanduser().resolve()
    except OSError:
        return False
    if engine == "gecko":
        g_spec = GECKO_SPECS_BY_ID.get(browser_id)
        if g_spec is None:
            return False
        cand_roots = _gecko_candidate_roots_for_spec(g_spec)
    else:
        c_spec = CHROMIUM_SPECS_BY_ID.get(browser_id)
        if c_spec is None:
            return False
        cand_roots = _chromium_candidate_roots_for_spec(c_spec)
    for cand in cand_roots:
        try:
            rc = cand.expanduser().resolve()
            if resolved == rc or rc in resolved.parents or resolved in rc.parents:
                return True
        except OSError:
            continue
    return False


def resolve_browser_launch_target(
    engine: str,
    browser_id: str,
    launch_hint: Optional[str] = None,
    target_path: Optional[Path] = None,
    allow_custom_path_fallback: bool = False,
) -> Optional[Path]:
    if launch_hint:
        hp = Path(launch_hint).expanduser()
        if sys.platform == "darwin":
            bundle = _extract_outermost_macos_app_bundle(str(hp))
            if bundle is not None:
                return bundle
            if hp.is_file() or hp.is_dir():
                return hp
        elif hp.is_file():
            return hp

    if browser_id == "custom":
        return None
    if target_path is not None and not allow_custom_path_fallback:
        if not _is_path_under_known_browser_roots(engine, browser_id, target_path):
            return None

    if sys.platform == "darwin":
        if engine == "gecko":
            g_spec = GECKO_SPECS_BY_ID.get(browser_id)
            suffixes = g_spec.macos_app_suffixes if g_spec else ()
        else:
            suffixes = _chromium_app_suffixes_for_id(browser_id)
        app_dirs = (Path("/Applications"), Path.home() / "Applications")
        for sfx in suffixes:
            app_name = next((seg for seg in sfx.split("/") if seg.lower().endswith(".app")), "")
            if not app_name:
                continue
            for base_dir in app_dirs:
                cand_app = base_dir / app_name
                if cand_app.is_dir():
                    return cand_app
        return None

    if os.name == "nt":
        win_candidates: List[str] = []
        if engine == "gecko" and browser_id in GECKO_SPECS_BY_ID:
            win_candidates.extend(GECKO_SPECS_BY_ID[browser_id].win_exe_names)
        else:
            win_exe_map = {
                "chrome": "chrome.exe",
                "chrome-beta": "chrome.exe",
                "chrome-canary": "chrome.exe",
                "edge": "msedge.exe",
                "brave": "brave.exe",
                "vivaldi": "vivaldi.exe",
                "opera": "opera.exe",
                "arc": "Arc.exe",
                "helium": "helium.exe",
                "ego-lite": "ego-lite.exe",
                "ego": "ego.exe",
                "dia": "Dia.exe",
                "comet": "Comet.exe",
                "tabbit": "Tabbit.exe",
                "chromium": "chromium.exe",
            }
            if browser_id in win_exe_map:
                win_candidates.append(win_exe_map[browser_id])
        for exe_name in win_candidates:
            found_w = shutil.which(exe_name)
            if found_w:
                return Path(found_w)
        win_rel_dirs = {
            "chrome": ("Google/Chrome/Application/chrome.exe",),
            "chrome-beta": ("Google/Chrome Beta/Application/chrome.exe",),
            "chrome-canary": ("Google/Chrome SxS/Application/chrome.exe",),
            "edge": ("Microsoft/Edge/Application/msedge.exe",),
            "brave": ("BraveSoftware/Brave-Browser/Application/brave.exe",),
            "vivaldi": ("Vivaldi/Application/vivaldi.exe",),
            "opera": ("Programs/Opera/opera.exe", "Opera/opera.exe"),
            "firefox": ("Mozilla Firefox/firefox.exe",),
            "zen": ("Zen Browser/zen.exe",),
            "waterfox": ("Waterfox/waterfox.exe",),
            "librewolf": ("LibreWolf/librewolf.exe",),
            "floorp": ("Ablaze Floorp/floorp.exe", "Floorp/floorp.exe"),
        }
        win_bases = [
            Path(os.environ[k])
            for k in ("PROGRAMFILES", "PROGRAMFILES(X86)", "LOCALAPPDATA")
            if os.environ.get(k)
        ]
        for rel_exe in win_rel_dirs.get(browser_id, ()):
            for b_dir in win_bases:
                cand_exe = b_dir / rel_exe
                if cand_exe.is_file():
                    return cand_exe
        return None

    linux_bins: List[str] = []
    if engine == "gecko" and browser_id in GECKO_SPECS_BY_ID:
        linux_bins.extend(GECKO_SPECS_BY_ID[browser_id].linux_comm_names)
    else:
        linux_map = {
            "chrome": ("google-chrome", "google-chrome-stable"),
            "chrome-beta": ("google-chrome-beta",),
            "chrome-canary": ("google-chrome-unstable",),
            "brave": ("brave-browser", "brave"),
            "edge": ("microsoft-edge", "microsoft-edge-stable"),
            "vivaldi": ("vivaldi", "vivaldi-stable"),
            "opera": ("opera",),
            "helium": ("helium", "helium-browser"),
            "ego-lite": ("ego-lite", "ego"),
            "ego": ("ego",),
            "dia": ("dia",),
            "comet": ("comet",),
            "tabbit": ("tabbit",),
            "chromium": ("chromium", "chromium-browser"),
        }
        linux_bins.extend(linux_map.get(browser_id, (browser_id,)))
    for b_name in linux_bins:
        w_path = shutil.which(b_name)
        if w_path:
            return Path(w_path)
    return None


def launch_browser_target(
    launch_path: Optional[Path],
    running_check: Optional[Callable[[], bool]] = None,
    wait_timeout_sec: float = 2.5,
    reopen_url: Optional[str] = None,
) -> bool:
    if launch_path is None:
        return False
    safe_reopen_url: Optional[str] = None
    if isinstance(reopen_url, str):
        ru = reopen_url.strip()
        if ru.startswith(("http://", "https://")) and not any(c in ru for c in ("\x00", "\r", "\n")):
            safe_reopen_url = ru
    try:
        macos_bundle = _extract_outermost_macos_app_bundle(str(launch_path)) if sys.platform == "darwin" else None
        if sys.platform == "darwin" and macos_bundle is not None:
            clean_env = {
                k: v
                for k, v in os.environ.items()
                if not k.startswith(("WEBCODEX_", "DYLD_", "MOZ_LOG", "MOZ_HEADLESS", "MARIONETTE"))
                and k not in ("SDKROOT", "CPATH", "LIBRARY_PATH")
            }
            cmd = ["/usr/bin/open", "-a", str(macos_bundle)]
            if safe_reopen_url:
                cmd.append(safe_reopen_url)
            res = subprocess.run(
                cmd,
                capture_output=True,
                text=True,
                timeout=8,
                env=clean_env,
            )
            if res.returncode != 0:
                return False
        else:
            popen_kw: Dict[str, Any] = {
                "stdin": subprocess.DEVNULL,
                "stdout": subprocess.DEVNULL,
                "stderr": subprocess.DEVNULL,
                "close_fds": True,
            }
            if os.name == "nt":
                popen_kw["creationflags"] = (
                    getattr(subprocess, "DETACHED_PROCESS", 0x00000008)
                    | getattr(subprocess, "CREATE_NEW_PROCESS_GROUP", 0x00000200)
                )
            else:
                popen_kw["start_new_session"] = True
            argv_cmd = [str(launch_path)]
            if safe_reopen_url:
                argv_cmd.append(safe_reopen_url)
            proc = subprocess.Popen(argv_cmd, **popen_kw)
            threading.Thread(target=proc.wait, daemon=True).start()
    except Exception:
        return False

    if running_check is not None and wait_timeout_sec > 0:
        deadline = time.monotonic() + wait_timeout_sec
        while time.monotonic() < deadline:
            try:
                if running_check():
                    break
            except Exception:
                pass
            time.sleep(0.15)
    return True


def relaunch_gecko_browser(
    spec: GeckoBrowserSpec,
    zen_profile_path: Optional[Path] = None,
    launch_hint: Optional[str] = None,
    allow_custom_path_fallback: bool = False,
    reopen_url: Optional[str] = None,
) -> bool:
    _cleanup_dead_gecko_locks(zen_profile_path)
    target_app = resolve_browser_launch_target(
        "gecko",
        spec.browser_id,
        launch_hint=launch_hint,
        target_path=zen_profile_path,
        allow_custom_path_fallback=allow_custom_path_fallback,
    )
    ok = launch_browser_target(
        target_app,
        running_check=(lambda: is_zen_running(zen_profile_path)) if zen_profile_path is not None else None,
        reopen_url=reopen_url,
    )
    clear_runtime_caches(running_only=True)
    return ok


def relaunch_chromium_browser(
    spec: ChromiumBrowserSpec,
    root_or_profile_path: Optional[Path] = None,
    launch_hint: Optional[str] = None,
    allow_custom_path_fallback: bool = False,
    reopen_url: Optional[str] = None,
) -> bool:
    _cleanup_dead_chromium_locks(root_or_profile_path)
    target_app = resolve_browser_launch_target(
        "chromium",
        spec.browser_id,
        launch_hint=launch_hint,
        target_path=root_or_profile_path,
        allow_custom_path_fallback=allow_custom_path_fallback,
    )
    ok = launch_browser_target(
        target_app,
        running_check=(lambda: is_chromium_running(root_or_profile_path, spec)) if root_or_profile_path is not None else None,
        reopen_url=reopen_url,
    )
    clear_runtime_caches(running_only=True)
    return ok


def _ensure_chromium_cookies_initialized(conn: sqlite3.Connection) -> int:
    cur = conn.cursor()
    cur.execute("SELECT name FROM sqlite_master WHERE type='table' AND name='cookies'")
    if cur.fetchone() is None:
        cur.executescript(
            """
            PRAGMA journal_mode = WAL;
            CREATE TABLE IF NOT EXISTS meta(key LONGVARCHAR NOT NULL UNIQUE PRIMARY KEY, value LONGVARCHAR);
            INSERT OR REPLACE INTO meta VALUES ('mmap_status', '-1');
            INSERT OR REPLACE INTO meta VALUES ('version', '24');
            INSERT OR REPLACE INTO meta VALUES ('last_compatible_version', '24');
            CREATE TABLE cookies(
                creation_utc INTEGER NOT NULL,
                host_key TEXT NOT NULL,
                top_frame_site_key TEXT NOT NULL,
                name TEXT NOT NULL,
                value TEXT NOT NULL,
                encrypted_value BLOB NOT NULL,
                path TEXT NOT NULL,
                expires_utc INTEGER NOT NULL,
                is_secure INTEGER NOT NULL,
                is_httponly INTEGER NOT NULL,
                last_access_utc INTEGER NOT NULL,
                has_expires INTEGER NOT NULL,
                is_persistent INTEGER NOT NULL,
                priority INTEGER NOT NULL,
                samesite INTEGER NOT NULL,
                source_scheme INTEGER NOT NULL,
                source_port INTEGER NOT NULL,
                last_update_utc INTEGER NOT NULL,
                source_type INTEGER NOT NULL,
                has_cross_site_ancestor INTEGER NOT NULL
            );
            CREATE UNIQUE INDEX cookies_unique_index ON cookies(
                host_key, top_frame_site_key, has_cross_site_ancestor, name, path, source_scheme, source_port
            );
            """
        )
        return 24
    ver = 24
    try:
        cur.execute("SELECT value FROM meta WHERE key='version'")
        row = cur.fetchone()
        if row and str(row[0]).isdigit():
            ver = int(row[0])
    except sqlite3.Error:
        ver = 24
    return ver


def create_chromium_backup(
    target_profile: ArcProfileInfo,
    touched_idb_dir_names: Sequence[str] = (),
    *,
    touched_ext_ids: Sequence[str] = (),
    external_descriptor_paths: Sequence[Path] = (),
) -> Path:
    stamp = dt.datetime.now().strftime("%Y%m%d-%H%M%S")
    backups_root = target_profile.profile_dir / "c2f-session-backups"
    backup_dir = backups_root / f"backup-{stamp}"
    suffix_idx = 1
    while backup_dir.exists():
        backup_dir = backups_root / f"backup-{stamp}-{suffix_idx}"
        suffix_idx += 1
    backup_dir.mkdir(parents=True, exist_ok=True)
    if os.name != "nt":
        backups_root.chmod(0o700)
        backup_dir.chmod(0o700)

    rel_cookie = str(target_profile.cookies_db_path.relative_to(target_profile.profile_dir))
    core_files = [rel_cookie, rel_cookie + "-wal", rel_cookie + "-shm", rel_cookie + "-journal"]
    if touched_ext_ids:
        core_files.extend(["Preferences", "Secure Preferences"])
    backed_up_files: List[Dict[str, Any]] = []
    for rel in core_files:
        src = target_profile.profile_dir / rel
        if src.is_file():
            dst = backup_dir / "files" / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src, dst)
            if os.name != "nt":
                dst.chmod(0o600)
            backed_up_files.append({
                "name": rel,
                "existed": True,
                "sha256": hashlib.sha256(dst.read_bytes()).hexdigest(),
                "size": dst.stat().st_size,
            })
        else:
            backed_up_files.append({"name": rel, "existed": False})

    ls_dir = target_profile.profile_dir / "Local Storage" / "leveldb"
    ls_existed = ls_dir.is_dir()
    ls_hashes: Dict[str, str] = {}
    if ls_existed:
        ls_dst = backup_dir / "local_storage_leveldb"
        ls_dst.mkdir(parents=True, exist_ok=True)
        for item in sorted(ls_dir.iterdir(), key=lambda p: p.name):
            if item.is_file() and item.name != "LOCK":
                df = ls_dst / item.name
                shutil.copy2(item, df)
                if os.name != "nt":
                    df.chmod(0o600)
                ls_hashes[item.name] = hashlib.sha256(df.read_bytes()).hexdigest()

    idb_records: List[Dict[str, Any]] = []
    idb_root = target_profile.profile_dir / "IndexedDB"
    for dname in sorted(set(touched_idb_dir_names)):
        src_d = idb_root / dname
        if src_d.is_dir():
            dst_d = backup_dir / "indexeddb" / dname
            shutil.copytree(src_d, dst_d)
            fhashes: Dict[str, str] = {}
            for rp, _, fns in os.walk(dst_d):
                for fn in sorted(fns):
                    fp = Path(rp) / fn
                    if os.name != "nt":
                        fp.chmod(0o600)
                    fhashes[str(fp.relative_to(dst_d))] = hashlib.sha256(fp.read_bytes()).hexdigest()
            idb_records.append({"dir_name": dname, "existed": True, "files": fhashes})
        else:
            idb_records.append({"dir_name": dname, "existed": False})

    ext_settings_records: List[Dict[str, Any]] = []
    for kind_dir in ("Local Extension Settings", "Sync Extension Settings"):
        k_root = target_profile.profile_dir / kind_dir
        for eid in sorted(set(touched_ext_ids)):
            src_ed = k_root / eid
            rel_key = f"{kind_dir}/{eid}"
            if src_ed.is_dir():
                dst_ed = backup_dir / "ext_settings" / kind_dir / eid
                dst_ed.mkdir(parents=True, exist_ok=True)
                ehashes: Dict[str, str] = {}
                for item in sorted(src_ed.iterdir(), key=lambda p: p.name):
                    if item.is_file() and item.name != "LOCK":
                        df = dst_ed / item.name
                        shutil.copy2(item, df)
                        if os.name != "nt":
                            df.chmod(0o600)
                        ehashes[item.name] = hashlib.sha256(df.read_bytes()).hexdigest()
                ext_settings_records.append({"rel_dir": rel_key, "existed": True, "files": ehashes})
            else:
                ext_settings_records.append({"rel_dir": rel_key, "existed": False})

    ext_desc_records: List[Dict[str, Any]] = []
    for idx_ep, ep in enumerate(external_descriptor_paths):
        ep_res = Path(ep)
        if ep_res.is_file():
            dst_ep = backup_dir / "ext_descriptors" / f"{idx_ep}_{ep_res.name}"
            dst_ep.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(ep_res, dst_ep)
            ext_desc_records.append({
                "abs_path": str(ep_res),
                "backup_rel": f"ext_descriptors/{idx_ep}_{ep_res.name}",
                "existed": True,
                "sha256": hashlib.sha256(dst_ep.read_bytes()).hexdigest(),
            })
        elif ep_res.is_dir():
            dst_ep = backup_dir / "ext_descriptors" / f"{idx_ep}_{ep_res.name}"
            shutil.copytree(ep_res, dst_ep)
            ext_desc_records.append({
                "abs_path": str(ep_res),
                "backup_rel": f"ext_descriptors/{idx_ep}_{ep_res.name}",
                "existed": True,
                "is_dir": True,
            })
        else:
            ext_desc_records.append({"abs_path": str(ep_res), "existed": False})

    manifest = {
        "tool": "browser_sessions",
        "engine": "chromium",
        "version": TOOL_VERSION,
        "created_at": dt.datetime.now(dt.timezone.utc).isoformat(),
        "profile_path": str(target_profile.profile_dir),
        "files": backed_up_files,
        "local_storage": {"existed": ls_existed, "files": ls_hashes},
        "indexeddb": idb_records,
        "ext_settings": ext_settings_records,
        "ext_descriptors": ext_desc_records,
    }
    mpath = backup_dir / "manifest.json"
    mpath.write_text(json.dumps(manifest, indent=2, ensure_ascii=False), encoding="utf-8")
    if os.name != "nt":
        mpath.chmod(0o600)
    return backup_dir


def list_chromium_backups(profile_dir: Path) -> List[Path]:
    b_root = profile_dir / "c2f-session-backups"
    if not b_root.is_dir():
        return []
    return sorted(
        [d for d in b_root.iterdir() if d.is_dir() and (d / "manifest.json").is_file()],
        key=lambda d: d.name,
        reverse=True,
    )


def rollback_chromium_backup(
    profile_dir: Path,
    spec: Optional[ChromiumBrowserSpec] = None,
    backup_dir: Optional[Path] = None,
    quit_target: bool = False,
    relaunch_target: bool = True,
    launch_hint: Optional[str] = None,
) -> Path:
    eff_spec = spec or infer_chromium_browser_spec(profile_dir)
    was_running = False
    captured_hint = launch_hint
    if is_chromium_running(profile_dir, eff_spec):
        if quit_target:
            was_running = True
            captured_hint = quit_chromium_gracefully(profile_dir, eff_spec) or captured_hint
        else:
            raise MigrationError(f"{eff_spec.display_name} 正在运行！回滚前请先退出该浏览器（或开启自动关闭并重启）。", "target_running")

    try:
        candidates = list_chromium_backups(profile_dir)
        if backup_dir is None:
            if not candidates:
                raise MigrationError(f"在 {profile_dir} 下未找到任何可回滚的备份。", "backup_not_found")
            backup_dir = candidates[0]

        mpath = backup_dir / "manifest.json"
        if not mpath.is_file():
            raise MigrationError(f"无效的备份目录（缺少 manifest.json）: {backup_dir}", "backup_invalid")
        manifest = json.loads(mpath.read_text(encoding="utf-8"))

        restored_rels: Set[str] = set()
        for entry in manifest.get("files", []):
            rel = str(entry["name"])
            dst = _resolve_safe_subpath(profile_dir, rel)
            restored_rels.add(rel)
            if entry.get("existed"):
                src = _resolve_safe_subpath(backup_dir / "files", rel)
                if not src.is_file() or hashlib.sha256(src.read_bytes()).hexdigest() != entry.get("sha256"):
                    raise MigrationError(f"备份文件校验失败: {src}", "backup_corrupt")
                dst.parent.mkdir(parents=True, exist_ok=True)
                tmp = dst.parent / f".{dst.name}.restore-tmp"
                shutil.copy2(src, tmp)
                if os.name != "nt":
                    tmp.chmod(0o600)
                os.replace(tmp, dst)
            else:
                dst.unlink(missing_ok=True)
        for cookie_rel in ("Network/Cookies", "Cookies"):
            for sidecar in (cookie_rel + "-shm", cookie_rel + "-journal", cookie_rel + "-wal"):
                if cookie_rel in restored_rels and sidecar not in restored_rels:
                    (profile_dir / sidecar).unlink(missing_ok=True)
        net_dir = profile_dir / "Network"
        if net_dir.is_dir():
            try:
                net_dir.rmdir()
            except OSError:
                pass

        def _atomic_swap_dir(staged_d: Path, dest_d: Path) -> None:
            dest_d.parent.mkdir(parents=True, exist_ok=True)
            if os.name != "nt":
                for root_w, dirs_w, files_w in os.walk(staged_d):
                    for dw in dirs_w:
                        try:
                            (Path(root_w) / dw).chmod(0o700)
                        except OSError:
                            pass
                    for fw in files_w:
                        try:
                            (Path(root_w) / fw).chmod(0o600)
                        except OSError:
                            pass
            bak_d = dest_d.parent / f".{dest_d.name}.prev-{os.getpid()}"
            if bak_d.exists():
                shutil.rmtree(bak_d)
            had_dest = dest_d.exists()
            if had_dest:
                os.replace(dest_d, bak_d)
            try:
                os.replace(staged_d, dest_d)
            except Exception:
                if had_dest and bak_d.exists() and not dest_d.exists():
                    try:
                        os.replace(bak_d, dest_d)
                    except OSError:
                        pass
                raise
            finally:
                if bak_d.exists():
                    shutil.rmtree(bak_d, ignore_errors=True)

        ls_info = manifest.get("local_storage", {})
        ls_dir = profile_dir / "Local Storage" / "leveldb"
        if ls_info.get("existed"):
            ls_src = backup_dir / "local_storage_leveldb"
            exp_files = ls_info.get("files") or {}
            for fn, sha in exp_files.items():
                sf = ls_src / fn
                if not sf.is_file() or hashlib.sha256(sf.read_bytes()).hexdigest() != sha:
                    raise MigrationError(f"Local Storage 备份校验失败: {sf}", "backup_corrupt")
            tmp_ls = ls_dir.parent / f".leveldb.restore-{os.getpid()}"
            if tmp_ls.exists():
                shutil.rmtree(tmp_ls)
            tmp_ls.mkdir(parents=True, exist_ok=True)
            for fn in exp_files:
                shutil.copy2(ls_src / fn, tmp_ls / fn)
            (tmp_ls / "LOCK").touch(exist_ok=True)
            _atomic_swap_dir(tmp_ls, ls_dir)
        elif "local_storage" in manifest and not ls_info.get("existed"):
            if ls_dir.exists():
                shutil.rmtree(ls_dir)

        idb_root = profile_dir / "IndexedDB"
        if any(r.get("existed") for r in manifest.get("indexeddb", [])):
            idb_root.mkdir(parents=True, exist_ok=True)
        for rec in manifest.get("indexeddb", []):
            dname = str(rec["dir_name"])
            td = _resolve_safe_subpath(idb_root, dname, err_label="IndexedDB 备份目录")
            if rec.get("existed"):
                sd = _resolve_safe_subpath(backup_dir / "indexeddb", dname, err_label="IndexedDB 备份源目录")
                for rp, sha in (rec.get("files") or {}).items():
                    sf = _resolve_safe_subpath(sd, str(rp), err_label="IndexedDB 备份文件")
                    if not sf.is_file() or hashlib.sha256(sf.read_bytes()).hexdigest() != sha:
                        raise MigrationError(f"IndexedDB 备份校验失败: {sf}", "backup_corrupt")
                tmp_td = idb_root / f".{dname}.restore-{os.getpid()}"
                if tmp_td.exists():
                    shutil.rmtree(tmp_td)
                tmp_td.parent.mkdir(parents=True, exist_ok=True)
                shutil.copytree(sd, tmp_td)
                _atomic_swap_dir(tmp_td, td)
            else:
                if td.exists():
                    shutil.rmtree(td)

        for erec in manifest.get("ext_settings", []):
            rel_d = str(erec["rel_dir"])
            td = _resolve_safe_subpath(profile_dir, rel_d, err_label="拓展配置备份目录")
            if erec.get("existed"):
                sd = _resolve_safe_subpath(backup_dir / "ext_settings", rel_d, err_label="拓展配置备份源目录")
                exp_f = erec.get("files") or {}
                for fn, sha in exp_f.items():
                    sf = _resolve_safe_subpath(sd, str(fn), err_label="拓展配置备份文件")
                    if not sf.is_file() or hashlib.sha256(sf.read_bytes()).hexdigest() != sha:
                        raise MigrationError(f"拓展配置备份校验失败: {sf}", "backup_corrupt")
                tmp_ed = td.parent / f".{td.name}.restore-{os.getpid()}"
                if tmp_ed.exists():
                    shutil.rmtree(tmp_ed)
                tmp_ed.mkdir(parents=True, exist_ok=True)
                for fn in exp_f:
                    shutil.copy2(sd / fn, tmp_ed / fn)
                (tmp_ed / "LOCK").touch(exist_ok=True)
                _atomic_swap_dir(tmp_ed, td)
            else:
                if td.exists():
                    shutil.rmtree(td)

        allowed_ext_desc_root = (profile_dir.parent.parent if profile_dir.parent.name == "User Data" else profile_dir.parent).resolve()
        for drec in manifest.get("ext_descriptors", []):
            ap = Path(str(drec["abs_path"]))
            if ap.is_symlink():
                raise MigrationError(f"外部拓展描述路径命中符号链接: {ap}", "backup_corrupt")
            ap_parent_res = ap.parent.resolve()
            if ap_parent_res != allowed_ext_desc_root and not ap_parent_res.is_relative_to(allowed_ext_desc_root):
                raise MigrationError(f"外部拓展描述路径越界: {ap}", "backup_corrupt")
            if drec.get("existed"):
                sb = _resolve_safe_subpath(backup_dir, str(drec["backup_rel"]), err_label="外部拓展备份源")
                if drec.get("is_dir"):
                    if not sb.is_dir():
                        raise MigrationError(f"外部拓展目录备份缺失: {sb}", "backup_corrupt")
                    ap.parent.mkdir(parents=True, exist_ok=True)
                    tmp_ed_dir = ap.parent / f".{ap.name}.restore-tmp-{os.getpid()}"
                    if tmp_ed_dir.exists():
                        shutil.rmtree(tmp_ed_dir)
                    shutil.copytree(sb, tmp_ed_dir, symlinks=False)
                    _atomic_swap_dir(tmp_ed_dir, ap)
                else:
                    if not sb.is_file():
                        raise MigrationError(f"外部拓展描述文件备份缺失: {sb}", "backup_corrupt")
                    if hashlib.sha256(sb.read_bytes()).hexdigest() != drec.get("sha256"):
                        raise MigrationError(f"外部拓展描述文件备份校验失败: {sb}", "backup_corrupt")
                    ap.parent.mkdir(parents=True, exist_ok=True)
                    tmp_ed_f = ap.parent / f".{ap.name}.restore-tmp-{os.getpid()}"
                    shutil.copy2(sb, tmp_ed_f)
                    if os.name != "nt":
                        tmp_ed_f.chmod(0o644)
                    os.replace(tmp_ed_f, ap)
            else:
                if ap.is_dir():
                    shutil.rmtree(ap, ignore_errors=True)
                else:
                    ap.unlink(missing_ok=True)
                if ap.parent.is_dir() and ap.parent.name in ("External Extensions", "Migrated Unpacked Extensions"):
                    try:
                        ap.parent.rmdir()
                    except OSError:
                        pass

        _cleanup_dead_chromium_locks(profile_dir)
        clear_runtime_caches()
        return backup_dir
    finally:
        if was_running and relaunch_target:
            relaunch_chromium_browser(eff_spec, profile_dir, launch_hint=captured_hint)


# --- PART 2: CHROMIUM WRITERS, GECKO STORAGE READER & PORTABLE ARCHIVE ---

import base64


def _encode_idb_key_prefix_bytes(db_id: int, os_id: int, idx_id: int) -> bytes:
    def _le_min(n: int) -> bytes:
        return n.to_bytes(1 if n == 0 else (n.bit_length() + 7) // 8, "little")

    db_b, os_b, idx_b = _le_min(db_id), _le_min(os_id), _le_min(idx_id)
    hdr = ((len(db_b) - 1) << 5) | ((len(os_b) - 1) << 2) | (len(idx_b) - 1)
    return bytes([hdr]) + db_b + os_b + idx_b


def _encode_idb_utf16be_with_len(s: str) -> bytes:
    raw = s.encode("utf-16-be", errors="surrogatepass")
    return _encode_varint(len(raw) // 2) + raw


def apply_cookies_to_chromium(
    target_profile: ArcProfileInfo,
    batches: Sequence[Tuple[List[ConvertedCookie], ProfileImportStats]],
    target_vault: EphemeralArcKeyVault,
    *,
    conflict_policy: str = "overwrite",
    dry_run: bool = False,
) -> Tuple[int, Optional[int]]:
    """Write converted session records into a Target Chromium SQLite database."""
    if conflict_policy not in ("newer", "overwrite", "skip"):
        raise ValueError(f"Unsupported conflict policy: {conflict_policy}")

    db_path = target_profile.cookies_db_path
    if dry_run:
        if db_path.is_file():
            with SQLiteSnapshot(db_path) as snap_db:
                conn = SQLiteSnapshot.connect_readonly(snap_db)
                try:
                    ver = _ensure_chromium_cookies_initialized(conn)
                    _write_or_sim_chromium_cookies(conn, batches, target_vault, db_version=ver, conflict_policy=conflict_policy, write=False)
                finally:
                    conn.close()
        else:
            conn = sqlite3.connect(":memory:")
            try:
                ver = _ensure_chromium_cookies_initialized(conn)
                _write_or_sim_chromium_cookies(conn, batches, target_vault, db_version=ver, conflict_policy=conflict_policy, write=False)
            finally:
                conn.close()
        return 24, None

    db_path.parent.mkdir(parents=True, exist_ok=True)
    conn = sqlite3.connect(str(db_path), timeout=15.0, isolation_level=None)
    try:
        conn.execute("PRAGMA busy_timeout = 10000")
        db_ver = _ensure_chromium_cookies_initialized(conn)
        _write_or_sim_chromium_cookies(conn, batches, target_vault, db_version=db_ver, conflict_policy=conflict_policy, write=True)
        try:
            conn.execute("PRAGMA wal_checkpoint(TRUNCATE)")
        except sqlite3.Error:
            pass
        cur = conn.cursor()
        cur.execute("PRAGMA quick_check")
        qc = cur.fetchone()
        if not qc or str(qc[0]).lower() != "ok":
            raise MigrationError(f"目标 Chromium 数据库自检异常: {qc}", "verify_failed")
        cur.execute("SELECT COUNT(*) FROM cookies")
        total_after = int(cur.fetchone()[0])
    finally:
        conn.close()
    if os.name != "nt" and db_path.is_file():
        db_path.chmod(0o600)
    return db_ver, total_after


def _write_or_sim_chromium_cookies(
    conn: sqlite3.Connection,
    batches: Sequence[Tuple[List[ConvertedCookie], ProfileImportStats]],
    target_vault: EphemeralArcKeyVault,
    *,
    db_version: int,
    conflict_policy: str,
    write: bool,
) -> None:
    cur = conn.cursor()
    cur.execute("PRAGMA table_info(cookies)")
    col_infos = cur.fetchall()
    col_names = [r[1] for r in col_infos]
    col_set = set(col_names)

    has_xsite = "has_cross_site_ancestor" in col_set
    has_port = "source_port" in col_set
    has_scheme = "source_scheme" in col_set
    upd_col = "last_update_utc" if "last_update_utc" in col_set else "creation_utc"
    part_col = "top_frame_site_key" if "top_frame_site_key" in col_set else "''"
    xsite_col = "has_cross_site_ancestor" if has_xsite else "0"
    scheme_col = "source_scheme" if has_scheme else "2"
    port_col = "source_port" if has_port else "443"

    cur.execute(
        f"SELECT rowid, host_key, {part_col}, {xsite_col}, name, path, {scheme_col}, {port_col}, creation_utc, {upd_col} FROM cookies"
    )
    existing_map: Dict[Tuple[Any, ...], Tuple[int, int, int, int, int]] = {}
    existing_all_rowids: Dict[Tuple[Any, ...], List[int]] = {}
    written_chr_ck_ts: Dict[Tuple[Any, ...], int] = {}
    existing_by_bd: Dict[str, Dict[Tuple[Any, ...], List[int]]] = {}
    used_creation: Set[int] = set()

    for rowid, hk, tfk, xsite, nm, pth, sch, prt, c_utc, u_utc in cur.fetchall():
        hk_s = str(hk or "")
        tfk_s = str(tfk or "")
        nm_s = str(nm or "")
        pth_s = str(pth or "/")
        ukey = (hk_s, tfk_s, nm_s, pth_s)
        rid_i = int(rowid)
        existing_all_rowids.setdefault(ukey, []).append(rid_i)
        bd = compute_base_domain(hk_s)
        if bd:
            existing_by_bd.setdefault(bd, {}).setdefault(ukey, []).append(rid_i)
        ts_us = chromium_utc_to_unix_us(int(u_utc or c_utc or 0))
        prev_ex = existing_map.get(ukey)
        if prev_ex is None or ts_us >= prev_ex[1]:
            existing_map[ukey] = (rid_i, ts_us, int(c_utc or 0), int(xsite or 0), int(prt or 0))
        if c_utc:
            used_creation.add(int(c_utc))

    def _alloc_chr_creation(unix_us: int) -> int:
        cand = max(1, unix_us + CHROMIUM_EPOCH_OFFSET_US)
        while cand in used_creation:
            cand += 1
        used_creation.add(cand)
        return cand

    def _cookie_ukey_and_fields(c: ConvertedCookie) -> Tuple[Tuple[Any, ...], Dict[str, Any]]:
        top_site = _decode_gecko_partition_key_to_top_site(c.origin_attributes, include_port=False)
        top_bd = compute_base_domain(urllib.parse.urlsplit(top_site).hostname or "") if top_site else ""
        xsite_val = 1 if (top_site and top_bd and top_bd != c.base_domain) else 0
        src_scheme = 2 if (c.scheme_map & 2 or c.is_secure) else (1 if (c.scheme_map & 1) else 0)
        src_port = 443 if (src_scheme == 2 or c.is_secure) else 80
        if c.same_site_modern == GECKO_SAMESITE_UNSET:
            ss_chr = -1
        else:
            ss_chr = c.same_site_modern

        is_sess = c.expiry_ms <= 0
        has_exp = 0 if is_sess else 1
        exp_chr = 0 if is_sess else (c.expiry_ms * 1000 + CHROMIUM_EPOCH_OFFSET_US)
        la_chr = max(1, c.last_accessed_us + CHROMIUM_EPOCH_OFFSET_US)
        t_eff_us = c.update_time_us or c.creation_time_us
        up_chr = max(1, t_eff_us + CHROMIUM_EPOCH_OFFSET_US)
        ukey = (c.host, top_site, c.name, c.path)
        fields = {
            "host_key": c.host,
            "top_frame_site_key": top_site,
            "name": c.name,
            "value": "",
            "path": c.path,
            "expires_utc": exp_chr,
            "is_secure": c.is_secure,
            "is_httponly": c.is_httponly,
            "last_access_utc": la_chr,
            "has_expires": has_exp,
            "is_persistent": has_exp,
            "priority": 1,
            "samesite": ss_chr,
            "source_scheme": src_scheme,
            "source_port": src_port,
            "last_update_utc": up_chr,
            "source_type": 2,
            "has_cross_site_ancestor": xsite_val,
            "is_same_party": 0,
        }
        return ukey, fields

    incoming_max_ts: Dict[str, int] = {}
    incoming_keys_by_bd: Dict[str, Set[Tuple[Any, ...]]] = {}
    for cookies, _ in batches:
        for c in cookies:
            uk, _ = _cookie_ukey_and_fields(c)
            incoming_keys_by_bd.setdefault(c.base_domain, set()).add(uk)
            t_in = c.update_time_us or c.creation_time_us
            if t_in > incoming_max_ts.get(c.base_domain, -1):
                incoming_max_ts[c.base_domain] = t_in

    bd_decision: Dict[str, bool] = {}
    for bd, inc_max in incoming_max_ts.items():
        ex_uks = existing_by_bd.get(bd)
        if not ex_uks:
            bd_decision[bd] = True
        elif conflict_policy == "overwrite":
            bd_decision[bd] = True
        elif conflict_policy == "skip":
            bd_decision[bd] = False
        else:
            ex_max = max((existing_map[k][1] for k in ex_uks if k in existing_map), default=0)
            bd_decision[bd] = inc_max >= ex_max

    quoted_cols = ", ".join(f'"{col}"' for col in col_names)
    placeholders = ", ".join("?" for _ in col_names)
    insert_sql = f"INSERT INTO cookies ({quoted_cols}) VALUES ({placeholders})"
    mut_cols = [col for col in col_names if col != "creation_utc"]
    set_expr = ", ".join(f'"{col}" = ?' for col in mut_cols)
    update_sql = f"UPDATE cookies SET {set_expr} WHERE rowid = ?"

    purged_bds: Set[str] = set()
    if write:
        conn.execute("BEGIN IMMEDIATE")
    try:
        for cookies, stats in batches:
            for c in cookies:
                uk, fields = _cookie_ukey_and_fields(c)
                bd = c.base_domain
                if conflict_policy in ("overwrite", "newer") and bd_decision.get(bd, False) and bd not in purged_bds:
                    purged_bds.add(bd)
                    ex_uks = existing_by_bd.get(bd) or {}
                    keep_set = incoming_keys_by_bd.get(bd, set())
                    for old_uk, old_rowids in list(ex_uks.items()):
                        if old_uk not in keep_set:
                            for old_rowid in old_rowids:
                                if write and old_rowid > 0:
                                    cur.execute("DELETE FROM cookies WHERE rowid = ?", (old_rowid,))
                                stats.purged_stale += 1
                            existing_map.pop(old_uk, None)
                            existing_all_rowids.pop(old_uk, None)

                existing = existing_map.get(uk)
                if existing is None:
                    if conflict_policy == "newer" and not bd_decision.get(bd, True):
                        stats.skipped_existing += 1
                        continue
                    c_chr = _alloc_chr_creation(c.creation_time_us)
                    enc_blob = encrypt_chromium_cookie_value(target_vault, c.host, c.value, db_version=db_version) if write else b"v10sim"
                    fields["creation_utc"] = c_chr
                    fields["encrypted_value"] = enc_blob
                    if write:
                        row_vals = [
                            fields[col] if col in fields else (0 if "INT" in str(col_infos[idx][2] or "").upper() else "")
                            for idx, col in enumerate(col_names)
                        ]
                        cur.execute(insert_sql, row_vals)
                        new_rid = int(cur.lastrowid or 0)
                    else:
                        new_rid = -1
                    t_store_us = c.update_time_us or c.creation_time_us
                    existing_map[uk] = (new_rid, t_store_us, c_chr, int(fields["has_cross_site_ancestor"]), int(fields["source_port"]))
                    written_chr_ck_ts[uk] = t_store_us
                    stats.added += 1
                    stats.domain_counts[bd] = stats.domain_counts.get(bd, 0) + 1
                else:
                    rid, _, orig_c_chr, orig_xsite, orig_prt = existing
                    t_inc_us = c.update_time_us or c.creation_time_us
                    prev_cw_ts = written_chr_ck_ts.get(uk)
                    if (
                        conflict_policy == "skip"
                        or (conflict_policy == "newer" and prev_cw_ts is None and not bd_decision.get(bd, False))
                        or (conflict_policy == "newer" and prev_cw_ts is not None and t_inc_us > 0 and prev_cw_ts > t_inc_us)
                    ):
                        stats.skipped_existing += 1
                        continue
                    enc_blob = encrypt_chromium_cookie_value(target_vault, c.host, c.value, db_version=db_version) if write else b"v10sim"
                    fields["creation_utc"] = orig_c_chr
                    fields["encrypted_value"] = enc_blob
                    if orig_prt not in (0, 80, 443):
                        fields["source_port"] = orig_prt
                    if orig_xsite and fields.get("top_frame_site_key"):
                        fields["has_cross_site_ancestor"] = orig_xsite
                    if write and rid > 0:
                        for r_x in [rx for rx in existing_all_rowids.get(uk, []) if rx > 0 and rx != rid]:
                            cur.execute("DELETE FROM cookies WHERE rowid = ?", (r_x,))
                            stats.purged_stale += 1
                        existing_all_rowids[uk] = [rid]
                        upd_vals = [
                            fields[col] if col in fields else (0 if "INT" in str(next(ci[2] for ci in col_infos if ci[1] == col) or "").upper() else "")
                            for col in mut_cols
                        ] + [rid]
                        cur.execute(update_sql, upd_vals)
                    t_store_us = c.update_time_us or c.creation_time_us
                    existing_map[uk] = (rid, t_store_us, orig_c_chr, int(fields["has_cross_site_ancestor"]), int(fields["source_port"]))
                    written_chr_ck_ts[uk] = max(prev_cw_ts or 0, t_store_us)
                    stats.updated += 1
                    stats.domain_counts[bd] = stats.domain_counts.get(bd, 0) + 1
        if write:
            conn.execute("COMMIT")
    except Exception:
        if write:
            conn.execute("ROLLBACK")
        raise


def purge_chromium_waf_cookies(
    target_profile: ArcProfileInfo,
    target_domains: Optional[Set[str]] = None,
    *,
    exclude_domain_filters: Sequence[str] = (),
    purge_cross_engine_dbind: bool = False,
    dry_run: bool = False,
) -> int:
    db_path = target_profile.cookies_db_path
    if not db_path.is_file():
        return 0
    if dry_run:
        with SQLiteSnapshot(db_path) as snap:
            conn = SQLiteSnapshot.connect_readonly(snap)
            try:
                rows = conn.execute("SELECT rowid, host_key, name FROM cookies").fetchall()
            finally:
                conn.close()
        cnt = 0
        for _, hk, nm in rows:
            hk_s = str(hk or "")
            nm_s = str(nm or "")
            if not (is_transient_waf_cookie(nm_s) or (purge_cross_engine_dbind and is_cross_engine_bound_cookie(hk_s, nm_s))):
                continue
            if target_domains is not None and compute_base_domain(hk_s) not in target_domains:
                continue
            if exclude_domain_filters and not domain_matches_filter(hk_s, (), exclude_domain_filters):
                continue
            cnt += 1
        return cnt

    conn = sqlite3.connect(str(db_path), timeout=15.0)
    try:
        rows = conn.execute("SELECT rowid, host_key, name FROM cookies").fetchall()
        del_ids = [
            int(rid)
            for rid, hk, nm in rows
            if (is_transient_waf_cookie(str(nm or "")) or (purge_cross_engine_dbind and is_cross_engine_bound_cookie(str(hk or ""), str(nm or ""))))
            and (target_domains is None or compute_base_domain(str(hk or "")) in target_domains)
            and (not exclude_domain_filters or domain_matches_filter(str(hk or ""), (), exclude_domain_filters))
        ]
        if del_ids:
            conn.executemany("DELETE FROM cookies WHERE rowid = ?", [(rid,) for rid in del_ids])
            conn.commit()
            try:
                conn.execute("PRAGMA wal_checkpoint(TRUNCATE)")
            except sqlite3.Error:
                pass
        return len(del_ids)
    finally:
        conn.close()


def apply_local_storage_to_chromium(
    target_profile: ArcProfileInfo,
    ls_batches: Sequence[Tuple[List[Tuple[str, Dict[str, str], int]], ProfileImportStats]],
    *,
    conflict_policy: str = "overwrite",
    source_engine: Optional[str] = None,
    now_us: int,
    dry_run: bool = False,
) -> Set[str]:
    """Merge/replace web origins inside Target Chromium's `Local Storage/leveldb` using CRC32C LevelDB blocks."""
    ls_dir = target_profile.profile_dir / "Local Storage" / "leveldb"
    existing_raw = _read_all_leveldb_live_entries(ls_dir)
    existing_ls_map, existing_ts_map = read_arc_profile_local_storage(target_profile.profile_dir, use_cache=False)

    merged_raw: Dict[bytes, bytes] = dict(existing_raw)
    merged_raw[b"VERSION"] = b"1"
    changed_any = False
    preserved_discord_bds: Set[str] = set()
    written_chr_ls_ts: Dict[str, int] = {}

    for entries, stats in ls_batches:
        for orig_url, kv, src_ts_us in entries:
            if not kv:
                continue
            ex_kv = existing_ls_map.get(orig_url)
            ex_ts = existing_ts_map.get(orig_url, 0)
            orig_host_low = (urllib.parse.urlsplit(orig_url).hostname or "").lower()
            if ex_kv is not None:
                if orig_host_low in _DISCORD_WEB_HOSTS:
                    kv, keep_dst_discord = _resolve_discord_local_storage_merge(
                        kv,
                        ex_kv,
                        src_ts_us=src_ts_us,
                        dst_ts_us=ex_ts,
                    )
                    if keep_dst_discord:
                        bd_keep = compute_base_domain(orig_host_low)
                        if bd_keep:
                            preserved_discord_bds.add(bd_keep)
                        stats.ls_keys_skipped += len(kv)
                        continue
                    if conflict_policy == "newer" and src_ts_us > 0 and ex_ts > src_ts_us:
                        _, dst_tok_c, _, dst_out_c = _extract_discord_effective_auth(ex_kv)
                        _, inc_tok_c, _, _ = _extract_discord_effective_auth(kv)
                        if dst_tok_c and not dst_out_c and inc_tok_c == dst_tok_c:
                            stats.ls_keys_skipped += len(kv)
                            continue
                elif conflict_policy == "newer" and orig_url not in written_chr_ls_ts and src_ts_us > 0 and ex_ts > src_ts_us:
                    stats.ls_keys_skipped += len(kv)
                    continue

            if orig_host_low in _DISCORD_WEB_HOSTS:
                kv = _sanitize_discord_cross_engine_ls(kv, "chromium", source_engine=source_engine)

            prev_cls_ts = written_chr_ls_ts.get(orig_url)
            orig_prefix = b"_" + orig_url.encode("utf-8") + b"\x00"
            if conflict_policy in ("overwrite", "newer"):
                if prev_cls_ts is None:
                    for old_uk in [uk for uk in merged_raw if uk.startswith(orig_prefix)]:
                        del merged_raw[old_uk]
                    cur_kv_state: Dict[str, str] = {}
                else:
                    cur_kv_state = dict(existing_ls_map.get(orig_url) or {})
                for k_str, v_str in sorted(kv.items()):
                    if prev_cls_ts is not None and k_str in cur_kv_state:
                        if conflict_policy == "newer" and src_ts_us > 0 and prev_cls_ts > src_ts_us:
                            stats.ls_keys_skipped += 1
                            continue
                        stats.ls_keys_updated += 1
                    elif ex_kv and k_str in ex_kv:
                        stats.ls_keys_updated += 1
                    else:
                        stats.ls_keys_added += 1
                    cur_kv_state[k_str] = v_str
                    ek = encode_chromium_domstorage_string(k_str)
                    ev = encode_chromium_domstorage_string(v_str)
                    merged_raw[orig_prefix + ek] = ev
                size_acc = sum(
                    len(uk) - len(orig_prefix) + len(uv)
                    for uk, uv in merged_raw.items()
                    if uk.startswith(orig_prefix)
                )
                existing_ls_map[orig_url] = cur_kv_state
                existing_ts_map[orig_url] = max(prev_cls_ts or 0, src_ts_us)
                written_chr_ls_ts[orig_url] = max(prev_cls_ts or 0, src_ts_us)
                changed_any = True
            else:
                size_acc = 0
                wrote_orig = False
                for k_str, v_str in sorted(kv.items()):
                    ek = encode_chromium_domstorage_string(k_str)
                    uk = orig_prefix + ek
                    if uk in merged_raw:
                        stats.ls_keys_skipped += 1
                        size_acc += len(ek) + len(merged_raw[uk])
                        continue
                    ev = encode_chromium_domstorage_string(v_str)
                    merged_raw[uk] = ev
                    size_acc += len(ek) + len(ev)
                    stats.ls_keys_added += 1
                    wrote_orig = True
                    changed_any = True
                if not wrote_orig:
                    continue

            eff_ts_chr = (src_ts_us if src_ts_us > 0 else now_us) + CHROMIUM_EPOCH_OFFSET_US
            meta_proto = b"\x08" + _encode_varint(eff_ts_chr) + b"\x10" + _encode_varint(max(1, size_acc))
            merged_raw[b"META:" + orig_url.encode("utf-8")] = meta_proto
            stats.ls_origins_written += 1
            bd = compute_base_domain(urllib.parse.urlsplit(orig_url).hostname or "")
            if bd:
                stats.domain_counts[bd] = stats.domain_counts.get(bd, 0) + len(kv)

    if dry_run or not changed_any:
        return preserved_discord_bds

    sorted_puts: List[Tuple[bytes, Optional[bytes]]] = [(k, v) for k, v in sorted(merged_raw.items())]
    log_bytes, last_seq = build_leveldb_write_batches(sorted_puts, start_seq=1)
    man_bytes = build_leveldb_manifest_bytes("leveldb.BytewiseComparator", log_num=3, next_file_num=4, last_seq=last_seq)

    tmp_out = target_profile.profile_dir / "Local Storage" / f".leveldb-tmp-{os.getpid()}"
    if tmp_out.exists():
        shutil.rmtree(tmp_out)
    tmp_out.mkdir(parents=True, exist_ok=True)
    (tmp_out / "MANIFEST-000001").write_bytes(man_bytes)
    (tmp_out / "000003.log").write_bytes(log_bytes)
    (tmp_out / "CURRENT").write_text("MANIFEST-000001\n", encoding="utf-8")
    (tmp_out / "LOCK").write_bytes(b"")
    if os.name != "nt":
        for fn in ("MANIFEST-000001", "000003.log", "CURRENT", "LOCK"):
            (tmp_out / fn).chmod(0o600)
    ls_bak = ls_dir.parent / f".leveldb-prev-{os.getpid()}"
    if ls_bak.exists():
        shutil.rmtree(ls_bak)
    had_ls = ls_dir.exists()
    if had_ls:
        os.replace(ls_dir, ls_bak)
    try:
        os.replace(tmp_out, ls_dir)
    except Exception:
        if had_ls and ls_bak.exists() and not ls_dir.exists():
            try:
                os.replace(ls_bak, ls_dir)
            except OSError:
                pass
        raise
    finally:
        if ls_bak.exists():
            shutil.rmtree(ls_bak, ignore_errors=True)
    _LS_CACHE.clear()
    return preserved_discord_bds


def _origin_url_to_chromium_idb_dir_stem(orig_url: str) -> Optional[str]:
    try:
        parsed = urllib.parse.urlsplit(orig_url)
        port = parsed.port
    except ValueError:
        return None
    scheme = (parsed.scheme or "").lower()
    host = (parsed.hostname or "").lower()
    if scheme not in ("http", "https") or not host:
        return None
    if ":" in host:
        if os.name == "nt":
            return None
        host = f"[{host}]"
    default_port = 443 if scheme == "https" else 80
    port_num = 0 if (port is None or port == default_port) else int(port)
    return f"{scheme}_{host}_{port_num}"


def apply_firebase_idb_to_chromium(
    target_profile: ArcProfileInfo,
    fb_batches: Sequence[Tuple[List[Tuple[str, Dict[str, Dict[str, Any]], int, Optional[Path]]], ProfileImportStats]],
    *,
    conflict_policy: str = "overwrite",
    now_us: int,
    dry_run: bool = False,
) -> None:
    """Write Firebase Auth IndexedDB (`firebaseLocalStorageDb`) into Target Chromium's `IndexedDB/`."""
    idb_root = target_profile.profile_dir / "IndexedDB"
    pre_chr_fb_state: Dict[str, Tuple[bool, int]] = {}
    accum_chr_fb: Dict[str, Dict[str, Tuple[int, Dict[str, Any]]]] = {}
    batch_hits_by_stem: Dict[str, int] = {}

    for entries, stats in fb_batches:
        for orig_url, records, src_ts_us, src_chromium_prof_dir in entries:
            if not records:
                continue
            stem = _origin_url_to_chromium_idb_dir_stem(orig_url)
            if not stem:
                continue
            dst_ldb = idb_root / f"{stem}.indexeddb.leveldb"
            dst_blob = idb_root / f"{stem}.indexeddb.blob"

            if stem not in pre_chr_fb_state:
                ex_dir = dst_ldb.is_dir()
                d_ts = 0
                if ex_dir:
                    try:
                        data_mtimes = [
                            f.stat().st_mtime
                            for f in dst_ldb.iterdir()
                            if f.is_file() and f.suffix.lower() in (".ldb", ".sst", ".log")
                        ]
                        d_ts = int((max(data_mtimes) if data_mtimes else dst_ldb.stat().st_mtime) * 1_000_000)
                    except OSError:
                        d_ts = 0
                pre_chr_fb_state[stem] = (ex_dir, d_ts)
            pre_ex_dir, dst_ts = pre_chr_fb_state[stem]

            if pre_ex_dir:
                if conflict_policy == "skip":
                    continue
                if conflict_policy == "newer" and src_ts_us > 0 and dst_ts > src_ts_us:
                    continue

            batch_hits_by_stem[stem] = batch_hits_by_stem.get(stem, 0) + 1
            cur_c_acc = accum_chr_fb.setdefault(stem, {})
            for fk_c, robj_c in records.items():
                prev_c = cur_c_acc.get(fk_c)
                if prev_c is None:
                    cur_c_acc[fk_c] = (src_ts_us, robj_c)
                elif conflict_policy == "overwrite" or (conflict_policy == "newer" and src_ts_us >= prev_c[0]):
                    cur_c_acc[fk_c] = (src_ts_us, robj_c)
            eff_chr_records = {fk_k: rv_t[1] for fk_k, rv_t in cur_c_acc.items()}

            stats.idb_origins_written += 1
            stats.idb_records_written += len(records)
            bd = compute_base_domain(urllib.parse.urlsplit(orig_url).hostname or "")
            if bd:
                stats.domain_counts[bd] = stats.domain_counts.get(bd, 0) + len(records)
            if dry_run:
                continue

            def _atomic_swap_idb_dir(staged_p: Path, target_p: Path) -> None:
                if os.name != "nt":
                    for rw, dw_l, fw_l in os.walk(staged_p):
                        for d_n in dw_l:
                            try:
                                (Path(rw) / d_n).chmod(0o700)
                            except OSError:
                                pass
                        for f_n in fw_l:
                            try:
                                (Path(rw) / f_n).chmod(0o600)
                            except OSError:
                                pass
                prev_p = target_p.parent / f".{target_p.name}.prev-{os.getpid()}"
                if prev_p.exists():
                    shutil.rmtree(prev_p)
                existed_p = target_p.exists()
                if existed_p:
                    os.replace(target_p, prev_p)
                try:
                    os.replace(staged_p, target_p)
                except Exception:
                    if existed_p and prev_p.exists() and not target_p.exists():
                        try:
                            os.replace(prev_p, target_p)
                        except OSError:
                            pass
                    raise
                finally:
                    if prev_p.exists():
                        shutil.rmtree(prev_p, ignore_errors=True)

            existing_live: Dict[bytes, bytes] = {}
            existing_fb_db_ids: Set[int] = set()
            non_fb_db_ids: Set[int] = set()
            existing_origin_ident: Optional[str] = None
            max_seen_db_id = 0
            if dst_ldb.is_dir():
                has_ldb_data = any(
                    f.is_file() and f.suffix.lower() in (".ldb", ".sst", ".log") and f.stat().st_size > 0
                    for f in dst_ldb.iterdir()
                )
                try:
                    existing_live = _dump_idb_leveldb_live_records(dst_ldb)
                except Exception as dump_exc:
                    if has_ldb_data:
                        stats.warnings.append(f"跳过不可解析的目标 IndexedDB 目录 ({dst_ldb.name}): {dump_exc}")
                        continue
                    existing_live = {}
                raw_max_db = existing_live.get(b"\x00\x00\x00\x00\x01")
                if raw_max_db:
                    max_seen_db_id = max(max_seen_db_id, int.from_bytes(raw_max_db, "little"))
                for ukey, uval in existing_live.items():
                    try:
                        d_id, s_id, x_id, p_off = _decode_idb_key_prefix(ukey, 0)
                    except ValueError:
                        continue
                    max_seen_db_id = max(max_seen_db_id, d_id)
                    if d_id == 0 and s_id == 0 and x_id == 0 and p_off < len(ukey) and ukey[p_off] == 0xC9:
                        try:
                            oi_ex, p2 = _read_idb_utf16be_with_len(ukey, p_off + 1)
                            dn_ex, _ = _read_idb_utf16be_with_len(ukey, p2)
                            if oi_ex and not existing_origin_ident:
                                existing_origin_ident = oi_ex
                            alloc_id = int.from_bytes(uval, "little") if uval else 0
                            max_seen_db_id = max(max_seen_db_id, alloc_id)
                            if dn_ex == "firebaseLocalStorageDb":
                                if alloc_id > 0:
                                    existing_fb_db_ids.add(alloc_id)
                            elif alloc_id > 0:
                                non_fb_db_ids.add(alloc_id)
                        except Exception:
                            continue

            idb_root.mkdir(parents=True, exist_ok=True)
            if src_chromium_prof_dir is not None and not non_fb_db_ids and batch_hits_by_stem.get(stem, 1) == 1:
                src_ldb = src_chromium_prof_dir / "IndexedDB" / f"{stem}.indexeddb.leveldb"
                src_blob = src_chromium_prof_dir / "IndexedDB" / f"{stem}.indexeddb.blob"
                src_has_non_fb = False
                if src_ldb.is_dir():
                    try:
                        for s_uk, _ in _dump_idb_leveldb_live_records(src_ldb).items():
                            try:
                                sd_id, ss_id, sx_id, sp_off = _decode_idb_key_prefix(s_uk, 0)
                                if sd_id == 0 and ss_id == 0 and sx_id == 0 and sp_off < len(s_uk) and s_uk[sp_off] == 0xC9:
                                    _, sp2 = _read_idb_utf16be_with_len(s_uk, sp_off + 1)
                                    sdn, _ = _read_idb_utf16be_with_len(s_uk, sp2)
                                    if sdn and sdn != "firebaseLocalStorageDb":
                                        src_has_non_fb = True
                                        break
                            except Exception:
                                continue
                    except Exception:
                        src_has_non_fb = True
                if src_ldb.is_dir() and not src_has_non_fb and src_ldb.resolve() != dst_ldb.resolve():
                    tmp_ldb_c = idb_root / f".{stem}.ldb-tmp-{os.getpid()}"
                    if tmp_ldb_c.exists():
                        shutil.rmtree(tmp_ldb_c)
                    shutil.copytree(src_ldb, tmp_ldb_c)
                    (tmp_ldb_c / "LOCK").write_bytes(b"")
                    _atomic_swap_idb_dir(tmp_ldb_c, dst_ldb)
                    if src_blob.is_dir():
                        tmp_blb_c = idb_root / f".{stem}.blob-tmp-{os.getpid()}"
                        if tmp_blb_c.exists():
                            shutil.rmtree(tmp_blb_c)
                        shutil.copytree(src_blob, tmp_blb_c)
                        _atomic_swap_idb_dir(tmp_blb_c, dst_blob)
                    elif dst_blob.exists():
                        shutil.rmtree(dst_blob)
                    _FIREBASE_IDB_CACHE.clear()
                    continue

            def _le_id_bytes(n: int) -> bytes:
                return n.to_bytes(1 if n <= 0 else (n.bit_length() + 7) // 8, "little")

            origin_ident = existing_origin_ident or f"{stem}@1"
            rec_count = len(eff_chr_records)
            if non_fb_db_ids:
                fb_db_id = min(existing_fb_db_ids) if existing_fb_db_ids else (max(max_seen_db_id, max(non_fb_db_ids)) + 1)
                new_max_db_id = max(max_seen_db_id, fb_db_id, max(non_fb_db_ids))
            else:
                fb_db_id = 1
                new_max_db_id = 1

            merged_map: Dict[bytes, bytes] = {}
            if non_fb_db_ids:
                for ukey, uval in existing_live.items():
                    if ukey == b"\x00\x00\x00\x00\x01":
                        continue
                    try:
                        d_id, s_id, x_id, p_off = _decode_idb_key_prefix(ukey, 0)
                    except ValueError:
                        merged_map[ukey] = uval
                        continue
                    if d_id in existing_fb_db_ids or d_id == fb_db_id:
                        continue
                    if d_id == 0 and s_id == 0 and x_id == 0 and p_off < len(ukey) and ukey[p_off] == 0xC9:
                        try:
                            _, p2 = _read_idb_utf16be_with_len(ukey, p_off + 1)
                            dn_ex, _ = _read_idb_utf16be_with_len(ukey, p2)
                            if dn_ex == "firebaseLocalStorageDb":
                                continue
                        except Exception:
                            pass
                    merged_map[ukey] = uval

            merged_map.setdefault(b"\x00\x00\x00\x00\x00", b"\x05")
            merged_map[b"\x00\x00\x00\x00\x01"] = _le_id_bytes(new_max_db_id)
            merged_map.setdefault(b"\x00\x00\x00\x00\x02", bytes.fromhex("150000000f"))
            merged_map.setdefault(b"\x00\x00\x00\x00\x32\x00", b"\x08\x01")
            merged_map[
                b"\x00\x00\x00\x00\xc9" + _encode_idb_utf16be_with_len(origin_ident) + _encode_idb_utf16be_with_len("firebaseLocalStorageDb")
            ] = _le_id_bytes(fb_db_id)

            db_meta_pfx = _encode_idb_key_prefix_bytes(fb_db_id, 0, 0)
            for tail_b, val_b in (
                (b"\x00", origin_ident.encode("utf-16-be")),
                (b"\x01", "firebaseLocalStorageDb".encode("utf-16-be")),
                (b"\x03", b"\x01"),
                (b"\x04", b"\x01"),
                (b"\x05", b"\x02"),
                (b"\x32\x01\x00", "firebaseLocalStorage".encode("utf-16-be")),
                (b"\x32\x01\x01", b"\x00\x00\x01\x09" + "fbase_key".encode("utf-16-be")),
                (b"\x32\x01\x02", b"\x00"),
                (b"\x32\x01\x03", b"\x00"),
                (b"\x32\x01\x04", _encode_varint(rec_count)),
                (b"\x32\x01\x05", b"\x1e"),
                (b"\x32\x01\x06", b"\x01"),
                (b"\x32\x01\x07", b"\x01"),
                (b"\xc8" + _encode_idb_utf16be_with_len("firebaseLocalStorage"), b"\x01"),
            ):
                merged_map[db_meta_pfx + tail_b] = val_b

            ver_no = 1
            for fk, fobj in sorted(eff_chr_records.items()):
                idb_k_tail = b"\x01" + _encode_idb_utf16be_with_len(fk)
                data_key = _encode_idb_key_prefix_bytes(fb_db_id, 1, 1) + idb_k_tail
                exists_key = _encode_idb_key_prefix_bytes(fb_db_id, 1, 2) + idb_k_tail
                merged_map[data_key] = encode_blink_v8_firebase_value(fobj, record_version=ver_no)
                merged_map[exists_key] = _encode_varint(ver_no)
                ver_no += 1

            idb_kvs: List[Tuple[bytes, Optional[bytes]]] = [(k_b, v_b) for k_b, v_b in merged_map.items()]
            log_b, last_seq = build_leveldb_write_batches(idb_kvs, start_seq=1)
            man_b = build_leveldb_manifest_bytes("idb_cmp1", log_num=3, next_file_num=4, last_seq=last_seq)
            tmp_idb_syn = idb_root / f".{stem}.syn-tmp-{os.getpid()}"
            if tmp_idb_syn.exists():
                shutil.rmtree(tmp_idb_syn)
            tmp_idb_syn.mkdir(parents=True, exist_ok=True)
            (tmp_idb_syn / "MANIFEST-000001").write_bytes(man_b)
            (tmp_idb_syn / "000003.log").write_bytes(log_b)
            (tmp_idb_syn / "CURRENT").write_text("MANIFEST-000001\n", encoding="utf-8")
            (tmp_idb_syn / "LOCK").write_bytes(b"")
            _atomic_swap_idb_dir(tmp_idb_syn, dst_ldb)
            if not non_fb_db_ids:
                if dst_blob.exists():
                    shutil.rmtree(dst_blob)
            elif dst_blob.is_dir():
                for old_fb_id in (existing_fb_db_ids | {fb_db_id}):
                    if old_fb_id <= 0 or old_fb_id in non_fb_db_ids:
                        continue
                    sub_p = dst_blob / f"{old_fb_id:x}"
                    if sub_p.is_dir() and not sub_p.is_symlink():
                        shutil.rmtree(sub_p, ignore_errors=True)
            _FIREBASE_IDB_CACHE.clear()


def read_and_convert_gecko_profile_cookies(
    gecko_prof: ZenProfileInfo,
    *,
    now_us: int,
    source_cid_filter: Optional[int] = None,
    target_cid_map: Optional[Dict[int, int]] = None,
    domain_filters: Sequence[str] = (),
    exclude_domain_filters: Sequence[str] = (),
    allowed_base_domains: Optional[Set[str]] = None,
    include_session: bool = False,
    session_ttl_hours: float = 24.0,
    partitioned_mode: str = "convert",
    strip_waf_cookies: bool = True,
    strip_cross_engine_bound: bool = False,
) -> Tuple[List[ConvertedCookie], ProfileImportStats]:
    stats = ProfileImportStats(
        arc_profile=gecko_prof.name,
        arc_display_name=gecko_prof.name,
        user_context_id=0,
        container_name="Default",
    )
    if not gecko_prof.cookies_db_path.is_file():
        return [], stats

    with SQLiteSnapshot(gecko_prof.cookies_db_path) as snap_db:
        conn = SQLiteSnapshot.connect_readonly(snap_db)
        try:
            cur = conn.cursor()
            cur.execute("PRAGMA user_version")
            r_ver = cur.fetchone()
            schema_ver = int(r_ver[0]) if r_ver and r_ver[0] else gecko_prof.schema_version
            use_ms = schema_ver >= 16
            cur.execute("PRAGMA table_info(moz_cookies)")
            cols = {r[1] for r in cur.fetchall()}
            upd_expr = "COALESCE(updateTime, creationTime, 0)" if "updateTime" in cols else "COALESCE(creationTime, 0)"
            cur.execute(
                f"""
                SELECT originAttributes, name, value, host, path, expiry,
                       COALESCE(lastAccessed, 0), COALESCE(creationTime, 0),
                       COALESCE(isSecure, 0), COALESCE(isHttpOnly, 0),
                       COALESCE(sameSite, 0), COALESCE(schemeMap, 0), {upd_expr}
                FROM moz_cookies
                ORDER BY host, name, path
                """
            )
            rows = cur.fetchall()
        finally:
            conn.close()

    stats.read_total = len(rows)
    now_ms = now_us // 1000
    converted: List[ConvertedCookie] = []

    for oa, name, val, host, raw_path, expiry, last_acc, c_time, is_sec, is_http, ss_val, sch_map, u_time in rows:
        oa_str = str(oa or "")
        src_cid = _extract_user_context_id_from_oa(oa_str)
        if src_cid >= 0x7FFFFFFF or "privateBrowsingId=" in oa_str:
            continue
        if source_cid_filter is not None and src_cid != source_cid_filter:
            continue

        host_str = str(host or "").strip().lower()
        name_str = str(name or "")
        val_str = str(val or "")
        path_str = str(raw_path or "/")
        if not path_str.startswith("/"):
            path_str = "/" + path_str
        base_dom = compute_base_domain(host_str)
        if not base_dom:
            stats.skipped_invalid += 1
            continue
        if allowed_base_domains is not None and base_dom not in allowed_base_domains:
            stats.skipped_domain_filter += 1
            continue
        if not domain_matches_filter(host_str, domain_filters, exclude_domain_filters):
            stats.skipped_domain_filter += 1
            continue
        if (strip_waf_cookies and is_transient_waf_cookie(name_str)) or (
            strip_cross_engine_bound and is_cross_engine_bound_cookie(host_str, name_str)
        ):
            stats.skipped_waf += 1
            continue

        raw_exp = int(expiry or 0)
        is_sess = raw_exp <= 0
        if is_sess:
            if not include_session:
                stats.skipped_session += 1
                continue
            exp_ms = now_ms + int(session_ttl_hours * 3600 * 1000)
            exp_sec = exp_ms // 1000
        else:
            exp_ms = min(MAX_UNIX_MILLIS, raw_exp if use_ms else raw_exp * 1000)
            exp_sec = min(MAX_UNIX_SECONDS, exp_ms // 1000)
            if exp_ms <= now_ms:
                stats.skipped_expired += 1
                continue

        top_site = _decode_gecko_partition_key_to_top_site(oa_str)
        enc_pk: Optional[str] = None
        is_part = 0
        if top_site:
            if partitioned_mode == "skip":
                stats.skipped_partitioned += 1
                continue
            enc_pk = format_gecko_partition_key(top_site)
            if enc_pk is None:
                stats.skipped_partitioned += 1
                continue
            is_part = 1

        sec_int = 1 if int(is_sec or 0) else 0
        http_int = 1 if int(is_http or 0) else 0
        if not validate_cookie_record(host_str, name_str, val_str, path_str, sec_int):
            stats.skipped_invalid += 1
            continue

        ss_in = int(ss_val if ss_val is not None else 256)
        if ss_in == GECKO_SAMESITE_UNSET:
            ss_mod, ss_leg, raw_ss = GECKO_SAMESITE_UNSET, 1, 0
        elif ss_in == 2:
            ss_mod, ss_leg, raw_ss = 2, 2, 2
        elif ss_in == 1:
            ss_mod, ss_leg, raw_ss = 1, 1, 1
        else:
            ss_mod, ss_leg, raw_ss = (0, 0, 0) if sec_int else (GECKO_SAMESITE_UNSET, 1, 0)

        dst_cid = target_cid_map.get(src_cid, src_cid) if target_cid_map is not None else src_cid
        converted.append(
            ConvertedCookie(
                origin_attributes=build_origin_attributes(dst_cid, enc_pk),
                name=name_str,
                value=val_str,
                host=host_str,
                base_domain=base_dom,
                path=path_str,
                expiry_sec=exp_sec,
                expiry_ms=exp_ms,
                last_accessed_us=int(last_acc or c_time or now_us),
                creation_time_us=int(c_time or now_us),
                update_time_us=int(u_time or c_time or now_us),
                is_secure=sec_int,
                is_httponly=http_int,
                same_site_modern=ss_mod,
                same_site_legacy=ss_leg,
                raw_same_site=raw_ss,
                scheme_map=int(sch_map or (2 if sec_int else 0)),
                is_partitioned=is_part,
                source_profile=gecko_prof.name,
            )
        )

    return converted, stats


PSB_MAGIC = b"PSBE1\x00"
PSB_MIN_ITERATIONS = 210_000
PSB_MAX_ITERATIONS = 5_000_000


def _has_lone_surrogate(s: str) -> bool:
    return any(0xD800 <= ord(ch) <= 0xDFFF for ch in s)


def _encode_bundle_obj(v: Any) -> Any:
    if isinstance(v, str):
        if _has_lone_surrogate(v):
            b64 = base64.b64encode(v.encode("utf-8", errors="surrogatepass")).decode("ascii")
            return {"$t": "u8sp", "v": b64}
        return v
    if isinstance(v, (bytes, bytearray)):
        return {"$t": "b64", "v": base64.b64encode(bytes(v)).decode("ascii")}
    if isinstance(v, list):
        return [_encode_bundle_obj(x) for x in v]
    if isinstance(v, dict):
        out: Dict[str, Any] = {}
        for k, val in v.items():
            ks = str(k)
            if ks.startswith(("__sp_k__:", "__sp_lit__:")):
                ks = "__sp_lit__:" + ks
            elif _has_lone_surrogate(ks):
                ks = "__sp_k__:" + base64.b64encode(ks.encode("utf-8", errors="surrogatepass")).decode("ascii")
            out[ks] = _encode_bundle_obj(val)
        if set(out.keys()) == {"$t", "v"}:
            return {"$t": "esc", "v": out}
        return out
    return v


def _unescape_bundle_dict_key(k: Any) -> str:
    ks = str(k)
    if ks.startswith("__sp_k__:"):
        return base64.b64decode(ks[len("__sp_k__:"):]).decode("utf-8", errors="surrogatepass")
    if ks.startswith("__sp_lit__:"):
        return ks[len("__sp_lit__:"):]
    return ks


def _decode_bundle_obj(v: Any) -> Any:
    if isinstance(v, list):
        return [_decode_bundle_obj(x) for x in v]
    if isinstance(v, dict):
        if set(v.keys()) == {"$t", "v"} and isinstance(v.get("$t"), str):
            tag = v["$t"]
            if tag == "u8sp":
                return base64.b64decode(v["v"]).decode("utf-8", errors="surrogatepass")
            if tag == "b64":
                return base64.b64decode(v["v"])
            if tag == "esc" and isinstance(v["v"], dict):
                return {_unescape_bundle_dict_key(k): _decode_bundle_obj(val) for k, val in v["v"].items()}
        return {_unescape_bundle_dict_key(k): _decode_bundle_obj(val) for k, val in v.items()}
    return v


def serialize_session_bundle_bytes(bundle_dict: Dict[str, Any], passphrase: Optional[str] = None) -> bytes:
    safe_obj = _encode_bundle_obj(bundle_dict)
    raw_json = _json_dumps_utf8_safe(safe_obj, separators=(",", ":")).encode("utf-8")
    if not passphrase:
        return raw_json

    salt = secrets.token_bytes(16)
    iv = secrets.token_bytes(16)
    iters = PSB_MIN_ITERATIONS
    dk = hashlib.pbkdf2_hmac("sha256", passphrase.encode("utf-8"), salt, iters, dklen=48)
    enc_key, mac_key = dk[:16], dk[16:48]
    ct = _DEFAULT_CBC_ENCRYPT(enc_key, iv, raw_json)
    if ct is None:
        raise MigrationError("会话包写入失败。", "encrypt_failed")
    header = PSB_MAGIC + struct.pack(">I", iters) + salt + iv
    mac = hmac.new(mac_key, header + ct, hashlib.sha256).digest()
    return header + ct + mac


def deserialize_session_bundle_bytes(raw_bytes: bytes, passphrase: Optional[str] = None) -> Dict[str, Any]:
    if raw_bytes.startswith(PSB_MAGIC):
        if not passphrase:
            raise MigrationError("该会话包已设置口令保护，请提供口令后再加载。", "bundle_encrypted")
        if len(raw_bytes) < 42 + 16 + 32:
            raise MigrationError("会话包长度损坏。", "bundle_corrupt")
        iters = struct.unpack_from(">I", raw_bytes, 6)[0]
        if iters < PSB_MIN_ITERATIONS or iters > PSB_MAX_ITERATIONS:
            raise MigrationError("会话包参数无效或已损坏。", "bundle_corrupt")
        salt = raw_bytes[10:26]
        iv = raw_bytes[26:42]
        ct = raw_bytes[42:-32]
        mac = raw_bytes[-32:]
        dk = hashlib.pbkdf2_hmac("sha256", passphrase.encode("utf-8"), salt, iters, dklen=48)
        enc_key, mac_key = dk[:16], dk[16:48]
        exp_mac = hmac.new(mac_key, raw_bytes[:-32], hashlib.sha256).digest()
        if not hmac.compare_digest(mac, exp_mac):
            raise MigrationError("会话包口令错误或文件完整性校验失败。", "bundle_auth_failed")
        dec_fn = _build_macos_commoncrypto_cbc_decryptor() or _build_cryptography_decryptors()[0] or _openssl_cbc_decrypt
        plain = dec_fn(enc_key, iv, ct)
        if plain is None:
            raise MigrationError("会话包读取失败。", "bundle_decrypt_failed")
        raw_bytes = plain

    try:
        parsed = json.loads(raw_bytes.decode("utf-8"))
    except Exception as exc:
        raise MigrationError(f"无效的会话包 JSON 格式: {exc}", "bundle_invalid") from exc
    decoded = _decode_bundle_obj(parsed)
    if not isinstance(decoded, dict) or decoded.get("format") != "browser-sessions-bundle":
        raise MigrationError("未识别的会话包格式标识。", "bundle_invalid")
    return decoded


# --- PART 3: UNIFIED 4-WAY ENDPOINT RESOLUTION, CATALOG DIFF, EXPORT/IMPORT & ORCHESTRATOR ---

@dataclasses.dataclass
class ResolvedEndpoint:
    engine: str  # "chromium" | "gecko"
    browser_id: str
    display_name: str
    root_path: Path
    chromium_spec: Optional[ChromiumBrowserSpec] = None
    gecko_spec: Optional[GeckoBrowserSpec] = None
    chromium_profiles: List[ArcProfileInfo] = dataclasses.field(default_factory=list)
    gecko_profiles: List[ZenProfileInfo] = dataclasses.field(default_factory=list)


def _detect_custom_path_engine(p: Path) -> str:
    if (
        (p / "profiles.ini").is_file()
        or (p / "installs.ini").is_file()
        or (p / "cookies.sqlite").is_file()
        or (p / "zen-sessions.jsonlz4").is_file()
        or (p / "containers.json").is_file()
        or (p / "storage" / "default").is_dir()
        or ((p / "Profiles").is_dir() and not (p / "User Data").is_dir() and not (p / "Local State").is_file())
    ):
        return "gecko"
    return "chromium"


def _identify_browser_id_from_exec_or_app(exec_or_app_path: str) -> Optional[str]:
    if not exec_or_app_path:
        return None
    norm = exec_or_app_path.strip().replace("\\", "/")
    app_segs = [seg.lower() for seg in norm.split("/") if seg.lower().endswith(".app")]
    if app_segs:
        outer_app = app_segs[0]
        app_map = {
            "helium.app": "helium",
            "ego lite.app": "ego-lite",
            "ego-lite.app": "ego-lite",
            "ego.app": "ego",
            "arc.app": "arc",
            "google chrome.app": "chrome",
            "google chrome canary.app": "chrome-canary",
            "google chrome beta.app": "chrome-beta",
            "dia.app": "dia",
            "comet.app": "comet",
            "tabbit.app": "tabbit",
            "tabbit browser.app": "tabbit",
            "brave browser.app": "brave",
            "microsoft edge.app": "edge",
            "vivaldi.app": "vivaldi",
            "opera.app": "opera",
            "chromium.app": "chromium",
            "zen.app": "zen",
            "zen browser.app": "zen",
            "firefox.app": "firefox",
            "firefox nightly.app": "firefox",
            "firefox developer edition.app": "firefox",
            "firefox beta.app": "firefox",
            "floorp.app": "floorp",
            "librewolf.app": "librewolf",
            "waterfox.app": "waterfox",
        }
        if outer_app in app_map:
            return app_map[outer_app]

    base = norm.rsplit("/", 1)[-1].lower()
    if base.endswith(".exe"):
        base = base[:-4]
    exe_map = {
        "helium": "helium",
        "helium-browser": "helium",
        "ego lite": "ego-lite",
        "ego-lite": "ego-lite",
        "egolite": "ego-lite",
        "ego": "ego",
        "arc": "arc",
        "google-chrome": "chrome",
        "google-chrome-stable": "chrome",
        "chrome": "chrome",
        "google-chrome-canary": "chrome-canary",
        "google-chrome-unstable": "chrome-canary",
        "google-chrome-beta": "chrome-beta",
        "dia": "dia",
        "comet": "comet",
        "tabbit": "tabbit",
        "brave": "brave",
        "brave-browser": "brave",
        "brave browser": "brave",
        "msedge": "edge",
        "microsoft-edge": "edge",
        "microsoft-edge-stable": "edge",
        "microsoft edge": "edge",
        "vivaldi": "vivaldi",
        "vivaldi-bin": "vivaldi",
        "opera": "opera",
        "chromium": "chromium",
        "chromium-browser": "chromium",
        "zen": "zen",
        "zen-bin": "zen",
        "firefox": "firefox",
        "firefox-bin": "firefox",
        "firefox-esr": "firefox",
        "floorp": "floorp",
        "floorp-bin": "floorp",
        "librewolf": "librewolf",
        "librewolf-bin": "librewolf",
        "waterfox": "waterfox",
        "waterfox-bin": "waterfox",
    }
    return exe_map.get(base)


_SYS_DEFAULT_BROWSER_CACHE: Tuple[float, Optional[str]] = (0.0, None)
_RUNNING_BROWSERS_CACHE: Tuple[float, Set[str]] = (0.0, set())
_EXT_STORAGE_SUMMARY_CACHE: Dict[str, Tuple[Any, ...]] = {}
_EXT_DOM_LS_CACHE: Dict[str, Tuple[Any, Dict[str, Dict[str, str]]]] = {}
_LOCAL_PEER_EXT_INDEX_CACHE: Tuple[float, Dict[str, Any]] = (0.0, {})
_AMO_LOOKUP_CACHE: Dict[str, Optional[Dict[str, Any]]] = {}
_AMO_CHROME_MAPPINGS_CACHE: Tuple[float, Optional[Dict[str, str]]] = (0.0, None)


def clear_runtime_caches(*, running_only: bool = False) -> None:
    global _SYS_DEFAULT_BROWSER_CACHE, _RUNNING_BROWSERS_CACHE, _LOCAL_PEER_EXT_INDEX_CACHE, _AMO_CHROME_MAPPINGS_CACHE
    with _CACHE_LOCK:
        _RUNNING_BROWSERS_CACHE = (0.0, set())
        if not running_only:
            _SYS_DEFAULT_BROWSER_CACHE = (0.0, None)
            _LOCAL_PEER_EXT_INDEX_CACHE = (0.0, {})
            _AMO_CHROME_MAPPINGS_CACHE = (0.0, None)
            _AMO_LOOKUP_CACHE.clear()
            _EXT_STORAGE_SUMMARY_CACHE.clear()
            _EXT_DOM_LS_CACHE.clear()
            _ENDPOINT_RICHNESS_CACHE.clear()
            _LS_CACHE.clear()
            _FIREBASE_IDB_CACHE.clear()
            _GECKO_LS_CACHE.clear()


def _detect_system_default_browser_id() -> Optional[str]:
    global _SYS_DEFAULT_BROWSER_CACHE
    now_mono = time.monotonic()
    with _CACHE_LOCK:
        if _SYS_DEFAULT_BROWSER_CACHE[0] > 0.0 and (now_mono - _SYS_DEFAULT_BROWSER_CACHE[0] < 5.0):
            return _SYS_DEFAULT_BROWSER_CACHE[1]
    detected: Optional[str] = None
    if sys.platform == "darwin":
        try:
            import plistlib
            ls_plist = Path.home() / "Library/Preferences/com.apple.LaunchServices/com.apple.launchservices.secure.plist"
            if ls_plist.is_file():
                data = plistlib.loads(ls_plist.read_bytes())
                bundle_map = {
                    "net.imput.helium": "helium",
                    "com.citrolabs.egolite": "ego-lite",
                    "com.citrolabs.ego-lite": "ego-lite",
                    "com.citrolabs.ego": "ego",
                    "company.thebrowser.browser": "arc",
                    "company.thebrowser.dia": "dia",
                    "com.google.chrome": "chrome",
                    "com.google.chrome.canary": "chrome-canary",
                    "com.google.chrome.beta": "chrome-beta",
                    "com.brave.browser": "brave",
                    "com.microsoft.edgemac": "edge",
                    "com.vivaldi.vivaldi": "vivaldi",
                    "com.operasoftware.opera": "opera",
                    "org.chromium.chromium": "chromium",
                    "app.zen-browser.zen": "zen",
                    "io.github.zen_browser.zen": "zen",
                    "org.mozilla.firefox": "firefox",
                    "org.mozilla.nightly": "firefox",
                    "org.mozilla.firefoxdeveloperedition": "firefox",
                    "org.ablaze.floorp": "floorp",
                    "io.gitlab.librewolf-community.librewolf": "librewolf",
                    "net.waterfox.waterfox": "waterfox",
                }
                for h in data.get("LSHandlers", []):
                    if not isinstance(h, dict):
                        continue
                    if h.get("LSHandlerURLScheme") in ("https", "http") or h.get("LSHandlerContentType") == "public.html":
                        role = str(h.get("LSHandlerRoleAll") or "").strip().lower()
                        if role in bundle_map:
                            detected = bundle_map[role]
                            break
        except Exception:
            pass
    with _CACHE_LOCK:
        _SYS_DEFAULT_BROWSER_CACHE = (now_mono, detected)
    return detected


def _snapshot_running_browser_ids() -> Set[str]:
    global _RUNNING_BROWSERS_CACHE
    now_mono = time.monotonic()
    with _CACHE_LOCK:
        if _RUNNING_BROWSERS_CACHE[0] > 0.0 and (now_mono - _RUNNING_BROWSERS_CACHE[0] < 0.75):
            return set(_RUNNING_BROWSERS_CACHE[1])
    running: Set[str] = set()
    if sys.platform == "darwin":
        try:
            res = subprocess.run(["ps", "-ax", "-o", "comm="], capture_output=True, text=True, timeout=2.5)
            if res.returncode == 0:
                for line in res.stdout.splitlines():
                    bid = _identify_browser_id_from_exec_or_app(line.strip())
                    if bid:
                        running.add(bid)
        except Exception:
            pass
    elif os.name != "nt":
        for g_spec in GECKO_BROWSER_SPECS:
            if _find_gecko_main_pids(g_spec):
                running.add(g_spec.browser_id)
        for c_spec in CHROMIUM_BROWSER_SPECS:
            if _find_chromium_main_pids(c_spec):
                running.add(c_spec.browser_id)
    with _CACHE_LOCK:
        _RUNNING_BROWSERS_CACHE = (now_mono, set(running))
    return running


def _endpoint_recent_activity_mtime(engine: str, root_path: Path) -> float:
    best = 0.0
    candidates: List[Path] = [root_path]
    if engine == "chromium":
        ud = root_path / "User Data" if (root_path / "User Data").is_dir() else root_path
        candidates.append(ud / "Local State")
        pdirs = [ud / "Default"]
        try:
            pdirs.extend(sorted(ud.glob("Profile *"))[:12])
        except OSError:
            pass
        for pd in pdirs:
            if pd.is_dir():
                candidates.extend([
                    pd / "Network" / "Cookies",
                    pd / "Network" / "Cookies-wal",
                    pd / "Cookies",
                    pd / "Cookies-wal",
                    pd / "Preferences",
                ])
    else:
        candidates.extend([
            root_path / "cookies.sqlite",
            root_path / "cookies.sqlite-wal",
            root_path / "prefs.js",
            root_path / "profiles.ini",
        ])
        profs_dir = root_path / "Profiles"
        if profs_dir.is_dir():
            try:
                for child in profs_dir.iterdir():
                    if child.is_dir():
                        candidates.extend([child / "cookies.sqlite", child / "cookies.sqlite-wal", child / "prefs.js"])
            except OSError:
                pass
    for fp in candidates:
        try:
            st = fp.stat()
            if st.st_mtime > best:
                best = st.st_mtime
        except OSError:
            continue
    return best


def _quick_sqlite_row_count(db_path: Path, table: str) -> int:
    if table not in ("cookies", "moz_cookies"):
        return 0
    try:
        st = db_path.stat()
        if st.st_size < 4096:
            return 0
    except OSError:
        return 0
    try:
        uri = db_path.resolve().as_uri() + "?mode=ro"
        conn = sqlite3.connect(uri, uri=True, timeout=0.15)
        try:
            row = conn.execute(f"SELECT COUNT(*) FROM {table}").fetchone()
            return int(row[0]) if row and row[0] is not None else 0
        finally:
            conn.close()
    except sqlite3.OperationalError:
        try:
            with SQLiteSnapshot(db_path) as snap:
                conn2 = SQLiteSnapshot.connect_readonly(snap)
                try:
                    row = conn2.execute(f"SELECT COUNT(*) FROM {table}").fetchone()
                    return int(row[0]) if row and row[0] is not None else 0
                finally:
                    conn2.close()
        except Exception:
            return 0
    except Exception:
        return 0


def _endpoint_session_richness(engine: str, root_path: Path) -> Tuple[int, int, int]:
    ck_total = 0
    ls_signal = 0
    if engine == "chromium":
        ud = root_path / "User Data" if (root_path / "User Data").is_dir() else root_path
        pdirs = [ud / "Default"]
        try:
            pdirs.extend(sorted(ud.glob("Profile *"))[:12])
        except OSError:
            pass
        for pd in pdirs:
            if not pd.is_dir():
                continue
            cdb = pd / "Network" / "Cookies"
            if not cdb.is_file():
                cdb = pd / "Cookies"
            if cdb.is_file():
                ck_total += _quick_sqlite_row_count(cdb, "cookies")
            lsd = pd / "Local Storage" / "leveldb"
            if lsd.is_dir():
                try:
                    for f in lsd.iterdir():
                        if f.suffix in (".ldb", ".sst"):
                            ls_signal += 2
                        elif f.suffix == ".log" and f.stat().st_size > 4096:
                            ls_signal += 1
                except OSError:
                    pass
    else:
        g_dirs: List[Path] = []
        if (root_path / "cookies.sqlite").is_file() or (root_path / "storage" / "default").is_dir():
            g_dirs.append(root_path)
        profs_sub = root_path / "Profiles"
        if profs_sub.is_dir():
            try:
                g_dirs.extend([d for d in sorted(profs_sub.iterdir()) if d.is_dir()][:12])
            except OSError:
                pass
        if not g_dirs:
            try:
                g_dirs.extend([d for d in sorted(root_path.iterdir()) if d.is_dir() and ((d / "cookies.sqlite").is_file() or (d / "prefs.js").is_file())][:12])
            except OSError:
                pass
        for gd in g_dirs:
            cdb = gd / "cookies.sqlite"
            if cdb.is_file():
                ck_total += _quick_sqlite_row_count(cdb, "moz_cookies")
            sd = gd / "storage" / "default"
            if sd.is_dir():
                try:
                    ls_signal += sum(1 for d in sd.iterdir() if d.name.startswith(("https+++", "http+++")))
                except OSError:
                    pass
    is_meaningful = 1 if (ck_total >= 5 or ls_signal >= 2) else 0
    is_rich = 1 if (ck_total >= 25 or ls_signal >= 6) else 0
    weight = ck_total * 2 + ls_signal * 5
    return (is_meaningful, is_rich, weight)


_ENDPOINT_RICHNESS_CACHE: Dict[Tuple[str, str, int], Tuple[int, int, int]] = {}


def _score_browser_endpoint(
    engine: str,
    browser_id: str,
    root_path: Path,
    running_ids: Optional[Set[str]] = None,
    sys_default_id: Optional[str] = None,
    *,
    for_source: bool = False,
) -> Tuple[int, int, int, int, float, float]:
    r_ids = running_ids if running_ids is not None else _snapshot_running_browser_ids()
    d_id = sys_default_id if sys_default_id is not None else _detect_system_default_browser_id()
    is_run = 1 if browser_id in r_ids else 0
    is_def = 1 if (d_id and browser_id == d_id) else 0
    mtime = _endpoint_recent_activity_mtime(engine, root_path)
    r_key = (engine, str(root_path), int(mtime * 1000))
    with _CACHE_LOCK:
        cached_rich = _ENDPOINT_RICHNESS_CACHE.get(r_key)
    if cached_rich is None:
        cached_rich = _endpoint_session_richness(engine, root_path)
        with _CACHE_LOCK:
            if len(_ENDPOINT_RICHNESS_CACHE) >= 64:
                _ENDPOINT_RICHNESS_CACHE.clear()
            _ENDPOINT_RICHNESS_CACHE[r_key] = cached_rich
    is_meaningful, is_rich, weight = cached_rich
    if for_source:
        return (is_meaningful, is_rich, is_run, is_def, float(weight), mtime)
    return (is_run, is_def, is_meaningful, is_rich, float(weight), mtime)


def _detect_http_request_browser_id(
    client_address: Any,
    headers: Any,
    installed_ids: Set[str],
    server_port: int = 0,
) -> Optional[str]:
    if not installed_ids:
        return None

    # 1. Exact loopback TCP peer PID attribution (distinguishes Helium vs ego lite vs Arc vs Chrome even with identical UA)
    try:
        host_ip = str(client_address[0]) if client_address and len(client_address) >= 2 else ""
        client_port = int(client_address[1]) if client_address and len(client_address) >= 2 else 0
    except (ValueError, TypeError, IndexError):
        host_ip, client_port = "", 0

    if client_port > 0 and host_ip in ("127.0.0.1", "::1", "::ffff:127.0.0.1", "localhost"):
        my_pid = os.getpid()
        if os.name != "nt":
            lsof_bin = "/usr/sbin/lsof" if Path("/usr/sbin/lsof").is_file() else (shutil.which("lsof") or "")
            if lsof_bin:
                try:
                    res = subprocess.run(
                        [lsof_bin, "-nP", "-a", f"-iTCP:{client_port}", "-sTCP:ESTABLISHED", "-Fpn"],
                        capture_output=True,
                        text=True,
                        timeout=1.5,
                    )
                    peer_pids: List[int] = []
                    cur_lsof_pid: Optional[int] = None
                    cport_tok = f":{client_port}->"
                    sport_tok = f":{server_port}" if server_port > 0 else ""
                    for line in (res.stdout or "").splitlines():
                        if line.startswith("p") and line[1:].isdigit():
                            pval = int(line[1:])
                            cur_lsof_pid = pval if pval != my_pid else None
                        elif line.startswith("n") and cur_lsof_pid is not None:
                            if cport_tok in line and (not sport_tok or line.endswith(sport_tok)):
                                if cur_lsof_pid not in peer_pids:
                                    peer_pids.append(cur_lsof_pid)
                    for p_start in peer_pids:
                        cur_pid = p_start
                        for _ in range(4):
                            if cur_pid <= 1:
                                break
                            pr = subprocess.run(
                                ["ps", "-p", str(cur_pid), "-o", "ppid=,comm="],
                                capture_output=True,
                                text=True,
                                timeout=1.0,
                            )
                            parts = (pr.stdout or "").strip().split(None, 1)
                            if len(parts) == 2:
                                bid = _identify_browser_id_from_exec_or_app(parts[1])
                                if bid and bid in installed_ids:
                                    return bid
                                cur_pid = int(parts[0]) if parts[0].isdigit() else 0
                            else:
                                break
                except Exception:
                    pass
        else:
            try:
                ns = subprocess.run(["netstat", "-ano", "-p", "tcp"], capture_output=True, text=True, timeout=2.0)
                port_tail = f":{client_port}"
                srv_tail = f":{server_port}" if server_port > 0 else ""
                for line in (ns.stdout or "").splitlines():
                    cols = line.split()
                    if (
                        len(cols) >= 5
                        and cols[1].endswith(port_tail)
                        and (not srv_tail or cols[2].endswith(srv_tail))
                        and cols[3].upper() == "ESTABLISHED"
                        and cols[4].isdigit()
                    ):
                        wpid = int(cols[4])
                        if wpid == my_pid:
                            continue
                        tl = subprocess.run(["tasklist", "/FI", f"PID eq {wpid}", "/FO", "CSV", "/NH"], capture_output=True, text=True, timeout=1.5)
                        first_line = (tl.stdout or "").strip().splitlines()
                        if first_line:
                            exe_col = first_line[0].split(",", 1)[0].strip('"')
                            bid = _identify_browser_id_from_exec_or_app(exe_col)
                            if bid and bid in installed_ids:
                                return bid
            except Exception:
                pass

    # 2. HTTP X-Browser-Hint, Sec-CH-UA & User-Agent brand token fallback
    if headers is not None:
        hint_ua = str(headers.get("X-Browser-Hint") or "")
        sec_ua = str(headers.get("Sec-CH-UA") or "")
        raw_ua = str(headers.get("User-Agent") or "")
        combined = f"{hint_ua} {sec_ua} {raw_ua}".lower()
        for token, bid in (
            ("helium", "helium"),
            ("ego lite", "ego-lite"),
            ("egolite", "ego-lite"),
            ("ego/", "ego"),
            ('"ego"', "ego"),
            ("zen/", "zen"),
            ("zenbrowser", "zen"),
            ("floorp", "floorp"),
            ("librewolf", "librewolf"),
            ("waterfox", "waterfox"),
            ("edg/", "edge"),
            ("microsoft edge", "edge"),
            ("opr/", "opera"),
            ("opera", "opera"),
            ("vivaldi", "vivaldi"),
            ("brave", "brave"),
            ("dia/", "dia"),
            ("comet/", "comet"),
            ("tabbit", "tabbit"),
            ("arc/", "arc"),
            ("chrome canary", "chrome-canary"),
            ("chrome beta", "chrome-beta"),
            ("firefox/", "firefox"),
        ):
            if token in combined and bid in installed_ids:
                return bid
        if "google chrome" in f"{hint_ua} {sec_ua}".lower() and "chrome" in installed_ids:
            return "chrome"

    return None


def discover_all_browser_endpoints(*, for_source: bool = False) -> List[Dict[str, str]]:
    running_ids = _snapshot_running_browser_ids()
    sys_def_id = _detect_system_default_browser_id()
    scored: List[Tuple[Tuple[int, int, int, int, float, float], Dict[str, str]]] = []
    for c_spec, c_root in discover_installed_chromium_browsers():
        score = _score_browser_endpoint("chromium", c_spec.browser_id, c_root, running_ids, sys_def_id, for_source=for_source)
        scored.append((score, {"id": c_spec.browser_id, "name": c_spec.display_name, "engine": "chromium", "root": str(c_root)}))
    for g_spec, g_root, _ in discover_installed_gecko_browsers():
        score = _score_browser_endpoint("gecko", g_spec.browser_id, g_root, running_ids, sys_def_id, for_source=for_source)
        scored.append((score, {"id": g_spec.browser_id, "name": g_spec.display_name, "engine": "gecko", "root": str(g_root)}))
    scored.sort(key=lambda item: item[0], reverse=True)
    return [item[1] for item in scored]


def _normalize_browser_id_alias(raw: str) -> str:
    s = raw.strip().lower()
    compact = re.sub(r"[\s_()\-]+", "", s)
    alias_map = {
        "egolite": "ego-lite",
        "ego": "ego",
        "googlechrome": "chrome",
        "chrome": "chrome",
        "googlechromecanary": "chrome-canary",
        "chromecanary": "chrome-canary",
        "canary": "chrome-canary",
        "googlechromebeta": "chrome-beta",
        "chromebeta": "chrome-beta",
        "helium": "helium",
        "arc": "arc",
        "dia": "dia",
        "comet": "comet",
        "tabbit": "tabbit",
        "tabbitbrowser": "tabbit",
        "brave": "brave",
        "bravebrowser": "brave",
        "microsoftedge": "edge",
        "msedge": "edge",
        "edge": "edge",
        "vivaldi": "vivaldi",
        "opera": "opera",
        "chromium": "chromium",
        "zen": "zen",
        "zenbrowser": "zen",
        "firefox": "firefox",
        "mozillafirefox": "firefox",
        "floorp": "floorp",
        "librewolf": "librewolf",
        "waterfox": "waterfox",
    }
    return alias_map.get(compact, s)


def resolve_any_endpoint(
    selector: Any = None,
    *,
    prefer_engine: Optional[str] = None,
    exclude_id: Optional[str] = None,
    for_source: bool = False,
    include_storage_counts: bool = True,
) -> ResolvedEndpoint:
    if selector:
        sel_str = str(selector).strip()
        low = _normalize_browser_id_alias(sel_str)
        p_cand = Path(sel_str).expanduser()
        if low in CHROMIUM_SPECS_BY_ID and not p_cand.exists():
            c_spec, c_root = resolve_source_browser(low)
            c_profs = discover_arc_profiles(c_root, include_storage_counts=include_storage_counts)
            return ResolvedEndpoint("chromium", c_spec.browser_id, c_spec.display_name, c_root, chromium_spec=c_spec, chromium_profiles=c_profs)
        if low in GECKO_SPECS_BY_ID and not p_cand.exists():
            g_spec, g_profs = resolve_target_browser_profiles(low)
            root_p = g_profs[0].path.parent if g_profs else Path(".")
            return ResolvedEndpoint("gecko", g_spec.browser_id, g_spec.display_name, root_p, gecko_spec=g_spec, gecko_profiles=g_profs)

        if p_cand.exists():
            rp = p_cand.resolve()
            eng = _detect_custom_path_engine(rp)
            if eng == "gecko":
                g_spec, g_profs = resolve_target_browser_profiles(rp)
                return ResolvedEndpoint("gecko", str(rp), g_spec.display_name, rp, gecko_spec=g_spec, gecko_profiles=g_profs)
            if ((rp / "Network" / "Cookies").is_file() or (rp / "Cookies").is_file() or (rp / "Preferences").is_file()) and not (rp / "Default").is_dir() and not (rp / "User Data").is_dir():
                c_spec = infer_chromium_browser_spec(rp.parent)
                all_p = discover_arc_profiles(rp.parent, include_storage_counts=include_storage_counts)
                matched_p = [x for x in all_p if x.profile_dir.resolve() == rp] or all_p
                return ResolvedEndpoint("chromium", str(rp.parent), c_spec.display_name, rp.parent, chromium_spec=c_spec, chromium_profiles=matched_p)
            c_spec, c_root = resolve_source_browser(rp)
            c_profs = discover_arc_profiles(c_root, include_storage_counts=include_storage_counts)
            return ResolvedEndpoint("chromium", str(c_root), c_spec.display_name, c_root, chromium_spec=c_spec, chromium_profiles=c_profs)

        raise MigrationError(f"未找到指定的浏览器或路径: {sel_str}", "browser_not_found")

    all_eps = discover_all_browser_endpoints(for_source=for_source)
    if prefer_engine:
        pref = [e for e in all_eps if e["engine"] == prefer_engine and e["id"] != exclude_id]
        if pref:
            return resolve_any_endpoint(pref[0]["id"], for_source=for_source, include_storage_counts=include_storage_counts)
    non_excl = [e for e in all_eps if e["id"] != exclude_id]
    if non_excl:
        return resolve_any_endpoint(non_excl[0]["id"], for_source=for_source, include_storage_counts=include_storage_counts)
    if all_eps:
        return resolve_any_endpoint(all_eps[0]["id"], for_source=for_source, include_storage_counts=include_storage_counts)
    raise MigrationError("本地未检测到任何受支持的 Chromium 或 Firefox/Gecko 浏览器目录。", "browser_not_found")


def _chromium_profile_activity_mtime(prof: ArcProfileInfo) -> float:
    best = 0.0
    for cand in (
        prof.profile_dir / "Network" / "Cookies-wal",
        prof.profile_dir / "Cookies-wal",
        prof.cookies_db_path,
        prof.profile_dir / "Preferences",
        prof.profile_dir / "Local Storage" / "leveldb",
    ):
        try:
            best = max(best, cand.stat().st_mtime)
        except OSError:
            pass
    return best


def select_chromium_profile(profiles: Sequence[ArcProfileInfo], selector: Optional[str] = None) -> ArcProfileInfo:
    if not profiles:
        raise MigrationError("未找到任何可用的目标 Chromium Profile。", "chromium_profile_not_found")
    if not selector:
        if len(profiles) <= 1:
            return profiles[0]
        by_dir = {p.dir_name: p for p in profiles}
        ls_path = profiles[0].profile_dir.parent / "Local State"
        if ls_path.is_file() and not ls_path.is_symlink():
            try:
                if ls_path.stat().st_size <= 16 * 1024 * 1024:
                    ls_obj = json.loads(ls_path.read_text(encoding="utf-8"))
                    prof_meta = ls_obj.get("profile") or {}
                    last_used = prof_meta.get("last_used")
                    if isinstance(last_used, str) and last_used in by_dir:
                        return by_dir[last_used]
                    last_active = prof_meta.get("last_active_profiles")
                    if isinstance(last_active, list):
                        act_cands = [by_dir[d] for d in last_active if isinstance(d, str) and d in by_dir]
                        if act_cands:
                            return max(act_cands, key=_chromium_profile_activity_mtime)
            except Exception:
                pass
        default_prof = by_dir.get("Default")
        best_prof = max(profiles, key=_chromium_profile_activity_mtime)
        if default_prof is not None and _chromium_profile_activity_mtime(best_prof) <= _chromium_profile_activity_mtime(default_prof):
            return default_prof
        return best_prof if _chromium_profile_activity_mtime(best_prof) > 0 else (default_prof or profiles[0])
    needle = str(selector).strip().lower()
    for p in profiles:
        if needle in (p.dir_name.lower(), p.display_name.lower(), str(p.profile_dir).lower()):
            return p
    for p in profiles:
        if needle in p.dir_name.lower() or needle in p.display_name.lower():
            return p
    avail = ", ".join(f"{p.display_name} ({p.dir_name})" for p in profiles)
    raise MigrationError(f"未找到匹配的 Chromium Profile '{selector}'。可用列表: {avail}", "chromium_profile_not_found")


def _collect_target_domain_stats(
    target_ep: Optional[ResolvedEndpoint],
    target_profile_selector: Optional[str] = None,
) -> Tuple[Dict[str, List[int]], Dict[str, int], Set[str]]:
    ck_stats: Dict[str, List[int]] = {}
    ls_counts: Dict[str, int] = {}
    fb_bds: Set[str] = set()
    if target_ep is None:
        return ck_stats, ls_counts, fb_bds

    now_us = int(time.time() * 1_000_000)
    now_ms = now_us // 1000
    now_sec = now_us // 1_000_000

    if target_ep.engine == "gecko":
        zp = select_zen_profile(target_ep.gecko_profiles, target_profile_selector)
        if zp.cookies_db_path.is_file():
            try:
                with SQLiteSnapshot(zp.cookies_db_path) as snap:
                    conn = SQLiteSnapshot.connect_readonly(snap)
                    try:
                        cur = conn.cursor()
                        cur.execute("PRAGMA user_version")
                        r = cur.fetchone()
                        use_ms = (int(r[0]) if r and r[0] else zp.schema_version) >= 16
                        cols = {x[1] for x in cur.execute("PRAGMA table_info(moz_cookies)").fetchall()}
                        ts_expr = "COALESCE(updateTime, creationTime, 0)" if "updateTime" in cols else "COALESCE(creationTime, 0)"
                        thr = now_ms if use_ms else now_sec
                        oa_col = "originAttributes" if "originAttributes" in cols else "''"
                        for z_oa, z_host, z_ts in cur.execute(f"SELECT {oa_col}, host, {ts_expr} FROM moz_cookies WHERE expiry = 0 OR expiry > ?", (thr,)).fetchall():
                            oa_s = str(z_oa or "")
                            if _extract_user_context_id_from_oa(oa_s) >= 0x7FFFFFFF or "privateBrowsingId=" in oa_s:
                                continue
                            bd = compute_base_domain(str(z_host or ""))
                            if bd:
                                rec = ck_stats.setdefault(bd, [0, 0])
                                rec[0] += 1
                                rec[1] = max(rec[1], int(z_ts or 0))
                    finally:
                        conn.close()
            except Exception:
                pass
        ls_by_cid, _ = read_gecko_profile_local_storage(zp.path)
        t_seen_ls: Dict[str, Set[Tuple[str, str]]] = {}
        for orig_map in ls_by_cid.values():
            for orig_url, kv in orig_map.items():
                bd = compute_base_domain(urllib.parse.urlsplit(orig_url).hostname or "")
                if bd and isinstance(kv, dict):
                    s_set = t_seen_ls.setdefault(bd, set())
                    for k_nm in kv:
                        s_set.add((orig_url, str(k_nm)))
        for bd_k, s_set in t_seen_ls.items():
            ls_counts[bd_k] = len(s_set)
        fb_by_cid, _ = read_gecko_profile_firebase_auth(zp.path)
        for orig_map in fb_by_cid.values():
            for orig_url in orig_map:
                bd = compute_base_domain(urllib.parse.urlsplit(orig_url).hostname or "")
                if bd:
                    fb_bds.add(bd)
    else:
        try:
            cp = select_chromium_profile(target_ep.chromium_profiles, target_profile_selector)
        except MigrationError as cp_err:
            if cp_err.code == "chromium_profile_not_found" and target_profile_selector:
                cp = select_chromium_profile(target_ep.chromium_profiles, None)
            else:
                raise
        if cp.cookies_db_path.is_file():
            try:
                with SQLiteSnapshot(cp.cookies_db_path) as snap:
                    conn = SQLiteSnapshot.connect_readonly(snap)
                    try:
                        cur = conn.cursor()
                        cols = {x[1] for x in cur.execute("PRAGMA table_info(cookies)").fetchall()}
                        upd_c = "last_update_utc" if "last_update_utc" in cols else "creation_utc"
                        p_c = "has_expires" if "has_expires" in cols else "1"
                        for hk, exp_u, has_e, u_u in cur.execute(f"SELECT host_key, expires_utc, {p_c}, {upd_c} FROM cookies").fetchall():
                            is_s = int(has_e or 0) == 0 or int(exp_u or 0) <= 0
                            if not is_s and (int(exp_u) - CHROMIUM_EPOCH_OFFSET_US) <= now_us:
                                continue
                            bd = compute_base_domain(str(hk or ""))
                            if bd:
                                rec = ck_stats.setdefault(bd, [0, 0])
                                rec[0] += 1
                                rec[1] = max(rec[1], chromium_utc_to_unix_us(int(u_u or 0)))
                    finally:
                        conn.close()
            except Exception:
                pass
        ls_m, _ = read_arc_profile_local_storage(cp.profile_dir)
        for orig_url, kv in ls_m.items():
            bd = compute_base_domain(urllib.parse.urlsplit(orig_url).hostname or "")
            if bd:
                ls_counts[bd] = ls_counts.get(bd, 0) + len(kv)
        fb_m, _ = read_arc_profile_firebase_auth(cp.profile_dir)
        for orig_url in fb_m:
            bd = compute_base_domain(urllib.parse.urlsplit(orig_url).hostname or "")
            if bd:
                fb_bds.add(bd)

    return ck_stats, ls_counts, fb_bds


def scan_any_site_catalog(
    source_ep: Optional[ResolvedEndpoint],
    *,
    source_profile_filters: Sequence[str] = (),
    target_ep: Optional[ResolvedEndpoint] = None,
    target_profile_selector: Optional[str] = None,
    bundle_data: Optional[Dict[str, Any]] = None,
) -> List[SiteCatalogEntry]:
    t_ck_stats, t_ls_counts, t_fb_bds = _collect_target_domain_stats(target_ep, target_profile_selector)
    now_us = int(time.time() * 1_000_000)
    now_ms = now_us // 1000
    grouped: Dict[str, Dict[str, Any]] = {}

    def _bucket(bd: str) -> Dict[str, Any]:
        b = grouped.get(bd)
        if b is None:
            b = {
                "hosts": set(), "profiles": set(), "persistent": 0, "session": 0,
                "partitioned": 0, "expired": 0, "names": set(), "auth_names": set(),
                "ls_origins": set(), "ls_seen_keys": set(), "ls_keys_total": 0, "ls_auth_keys": set(),
                "max_active_us": 0, "max_update_us": 0, "has_psidts": False,
                "waf_count": 0, "idb_auth_keys": set(),
                "nw_up_p": 0, "nw_up_s": 0, "nw_pt_p": 0, "nw_pt_s": 0,
                "wf_up_p": 0, "wf_up_s": 0, "wf_pt_p": 0, "wf_pt_s": 0,
            }
            grouped[bd] = b
        return b

    low_filters = {str(x).strip().lower() for x in source_profile_filters if str(x).strip()}
    src_eng_hint: Optional[str] = None
    if bundle_data is not None:
        b_eng = str((bundle_data.get("source") or {}).get("engine") or "").strip().lower()
        if b_eng in ("chromium", "gecko"):
            src_eng_hint = b_eng
    elif source_ep is not None:
        src_eng_hint = source_ep.engine
    is_cross_eng_scan = bool(src_eng_hint and target_ep is not None and src_eng_hint != target_ep.engine)

    if bundle_data is not None:
        bundle_exp_us = 0
        raw_exp_cat = str(bundle_data.get("exported_at") or "").strip()
        if raw_exp_cat:
            try:
                bundle_exp_us = max(0, int(dt.datetime.fromisoformat(raw_exp_cat.replace("Z", "+00:00")).timestamp() * 1_000_000))
            except Exception:
                bundle_exp_us = 0
        for prof in bundle_data.get("profiles", []):
            pid = str(prof.get("id") or "Default")
            plabel = str(prof.get("label") or pid)
            if low_filters and pid.lower() not in low_filters and plabel.lower() not in low_filters:
                continue
            for ck in prof.get("cookies", []):
                host_str = str(ck.get("host") or "").strip().lower()
                bd = compute_base_domain(host_str)
                if not bd:
                    continue
                nm_raw = str(ck.get("name") or "")
                path_str = str(ck.get("path") or "/")
                if not path_str.startswith("/"):
                    path_str = "/" + path_str
                sec_int = 1 if int(ck.get("is_secure") or 0) else 0
                if not validate_cookie_record(host_str, nm_raw, str(ck.get("value") or "x") or "x", path_str, sec_int):
                    continue
                top_s = str(ck.get("top_site") or "").strip()
                is_part = False
                if top_s:
                    if format_gecko_partition_key(top_s) is None:
                        continue
                    is_part = True
                b = _bucket(bd)
                exp_ms = int(ck.get("expiry_ms") or 0)
                is_sess = exp_ms <= 0
                if is_sess:
                    b["session"] += 1
                elif exp_ms <= now_ms:
                    b["expired"] += 1
                    continue
                else:
                    b["persistent"] += 1
                b["hosts"].add(host_str)
                b["profiles"].add(pid)
                if is_part:
                    b["partitioned"] += 1
                nm = nm_raw.strip()
                is_waf = bool(nm and (is_transient_waf_cookie(nm) or (is_cross_eng_scan and is_cross_engine_bound_cookie(host_str, nm))))
                if nm:
                    b["names"].add(nm)
                    if nm in ("__Secure-1PSIDTS", "__Secure-3PSIDTS"):
                        b["has_psidts"] = True
                    if is_waf:
                        b["waf_count"] += 1
                    elif is_likely_auth_cookie_name(nm, int(ck.get("is_httponly") or 0), sec_int):
                        b["auth_names"].add(nm)
                b[f"{'wf' if is_waf else 'nw'}_{'pt' if is_part else 'up'}_{'s' if is_sess else 'p'}"] += 1
                up_us = int(ck.get("update_us") or ck.get("creation_us") or 0)
                la_us = int(ck.get("last_accessed_us") or 0)
                b["max_active_us"] = max(b["max_active_us"], up_us, la_us)
                b["max_update_us"] = max(b["max_update_us"], up_us)
            raw_p_ls_ts = prof.get("local_storage_timestamps") if isinstance(prof.get("local_storage_timestamps"), dict) else {}
            raw_p_fb_ts = prof.get("firebase_idb_timestamps") if isinstance(prof.get("firebase_idb_timestamps"), dict) else {}
            ls_maps_to_scan: List[Tuple[Dict[str, Any], Dict[str, Any]]] = []
            if isinstance(prof.get("local_storage"), dict):
                ls_maps_to_scan.append((prof["local_storage"], raw_p_ls_ts))
            if isinstance(prof.get("local_storage_by_container"), dict):
                raw_lsc_ts = prof.get("local_storage_ts_by_container") if isinstance(prof.get("local_storage_ts_by_container"), dict) else {}
                for cid_s, cm_d in prof["local_storage_by_container"].items():
                    if str(cid_s).isdigit() and int(cid_s) < 0x7FFFFFFF and isinstance(cm_d, dict):
                        ct_d = raw_lsc_ts.get(str(cid_s)) if isinstance(raw_lsc_ts.get(str(cid_s)), dict) else raw_p_ls_ts
                        ls_maps_to_scan.append((cm_d, ct_d))
            for ls_src_map, ls_ts_map in ls_maps_to_scan:
                for orig_url, kv in ls_src_map.items():
                    ohost = (urllib.parse.urlsplit(orig_url).hostname or "").lower()
                    bd = compute_base_domain(ohost)
                    if not bd or not isinstance(kv, dict):
                        continue
                    b = _bucket(bd)
                    b["hosts"].add(ohost)
                    b["profiles"].add(pid)
                    b["ls_origins"].add(orig_url)
                    for k_name in kv:
                        b["ls_seen_keys"].add((orig_url, str(k_name)))
                        if is_likely_auth_local_storage_key(k_name):
                            b["ls_auth_keys"].add(k_name)
                    b["ls_keys_total"] = len(b["ls_seen_keys"])
                    orig_ts_us = int(ls_ts_map.get(orig_url, raw_p_ls_ts.get(orig_url, bundle_exp_us)) or 0)
                    b["max_active_us"] = max(b["max_active_us"], orig_ts_us)
                    b["max_update_us"] = max(b["max_update_us"], orig_ts_us)
            fb_maps_to_scan: List[Tuple[Dict[str, Any], Dict[str, Any]]] = []
            if isinstance(prof.get("firebase_idb"), dict):
                fb_maps_to_scan.append((prof["firebase_idb"], raw_p_fb_ts))
            if isinstance(prof.get("firebase_idb_by_container"), dict):
                raw_fbc_ts = prof.get("firebase_idb_ts_by_container") if isinstance(prof.get("firebase_idb_ts_by_container"), dict) else {}
                for cid_s, cm_d in prof["firebase_idb_by_container"].items():
                    if str(cid_s).isdigit() and int(cid_s) < 0x7FFFFFFF and isinstance(cm_d, dict):
                        ft_d = raw_fbc_ts.get(str(cid_s)) if isinstance(raw_fbc_ts.get(str(cid_s)), dict) else raw_p_fb_ts
                        fb_maps_to_scan.append((cm_d, ft_d))
            for fb_src_map, fb_ts_map in fb_maps_to_scan:
                for orig_url, recs in fb_src_map.items():
                    ohost = (urllib.parse.urlsplit(orig_url).hostname or "").lower()
                    bd = compute_base_domain(ohost)
                    if not bd or not isinstance(recs, dict):
                        continue
                    b = _bucket(bd)
                    b["hosts"].add(ohost)
                    b["profiles"].add(pid)
                    fb_ts_us = int(fb_ts_map.get(orig_url, raw_p_fb_ts.get(orig_url, bundle_exp_us)) or 0)
                    b["max_active_us"] = max(b["max_active_us"], fb_ts_us)
                    b["max_update_us"] = max(b["max_update_us"], fb_ts_us)
                    for fk in recs:
                        if str(fk).startswith("firebase:authUser:"):
                            b["idb_auth_keys"].add("firebase:authUser")

    elif source_ep is not None and source_ep.engine == "chromium":
        c_profs = source_ep.chromium_profiles
        if low_filters:
            c_profs = [p for p in c_profs if p.dir_name.lower() in low_filters or p.display_name.lower() in low_filters]
        raw_cat = scan_site_catalog(c_profs, None, is_cross_engine=(target_ep.engine != "chromium") if target_ep is not None else False)
        for e in raw_cat:
            bd = e.base_domain
            z_st = t_ck_stats.get(bd)
            e.zen_existing_count = z_st[0] if z_st else 0
            e.zen_ls_key_count = t_ls_counts.get(bd, 0)
            e.zen_idb_exists = bd in t_fb_bds
            e.arc_has_newer = ((e.last_active_ms * 1000) > z_st[1]) if (z_st and z_st[0] > 0) else True
        return raw_cat

    elif source_ep is not None and source_ep.engine == "gecko":
        g_profs = source_ep.gecko_profiles
        if low_filters:
            g_profs = [p for p in g_profs if p.name.lower() in low_filters or p.path.name.lower() in low_filters or str(p.path).lower() in low_filters]
        for gp in g_profs:
            if gp.cookies_db_path.is_file():
                try:
                    with SQLiteSnapshot(gp.cookies_db_path) as snap:
                        conn = SQLiteSnapshot.connect_readonly(snap)
                        try:
                            cur = conn.cursor()
                            r_v = cur.execute("PRAGMA user_version").fetchone()
                            use_ms = (int(r_v[0]) if r_v and r_v[0] else gp.schema_version) >= 16
                            cols = {x[1] for x in cur.execute("PRAGMA table_info(moz_cookies)").fetchall()}
                            upd_e = "COALESCE(updateTime, creationTime, 0)" if "updateTime" in cols else "COALESCE(creationTime, 0)"
                            path_e = "COALESCE(path,'/')" if "path" in cols else "'/'"
                            val_e = "COALESCE(value,'')" if "value" in cols else "''"
                            rows = cur.execute(
                                f"SELECT originAttributes, host, name, {val_e}, {path_e}, expiry, COALESCE(isSecure,0), COALESCE(isHttpOnly,0), COALESCE(lastAccessed,0), {upd_e} FROM moz_cookies"
                            ).fetchall()
                        finally:
                            conn.close()
                except Exception:
                    rows = []
                for oa, hk, nm, val_v, path_v, exp_v, is_s, is_h, la_u, up_u in rows:
                    oa_s = str(oa or "")
                    if _extract_user_context_id_from_oa(oa_s) >= 0x7FFFFFFF or "privateBrowsingId=" in oa_s:
                        continue
                    host_str = str(hk or "").strip().lower()
                    bd = compute_base_domain(host_str)
                    if not bd:
                        continue
                    nm_raw = str(nm or "")
                    path_s = str(path_v or "/")
                    if not path_s.startswith("/"):
                        path_s = "/" + path_s
                    if not validate_cookie_record(host_str, nm_raw, str(val_v or "x") or "x", path_s, 1 if int(is_s or 0) else 0):
                        continue
                    is_part = "partitionKey=" in oa_s
                    if is_part and not _decode_gecko_partition_key_to_top_site(oa_s):
                        continue
                    b = _bucket(bd)
                    raw_e = int(exp_v or 0)
                    is_sess = raw_e <= 0
                    if is_sess:
                        b["session"] += 1
                    else:
                        exp_ms = raw_e if use_ms else raw_e * 1000
                        if exp_ms <= now_ms:
                            b["expired"] += 1
                            continue
                        b["persistent"] += 1
                    b["hosts"].add(host_str)
                    b["profiles"].add(gp.name)
                    if is_part:
                        b["partitioned"] += 1
                    nm_s = nm_raw.strip()
                    is_waf = bool(nm_s and (is_transient_waf_cookie(nm_s) or (is_cross_eng_scan and is_cross_engine_bound_cookie(host_str, nm_s))))
                    if nm_s:
                        b["names"].add(nm_s)
                        if nm_s in ("__Secure-1PSIDTS", "__Secure-3PSIDTS"):
                            b["has_psidts"] = True
                        if is_waf:
                            b["waf_count"] += 1
                        elif is_likely_auth_cookie_name(nm_s, int(is_h or 0), int(is_s or 0)):
                            b["auth_names"].add(nm_s)
                    b[f"{'wf' if is_waf else 'nw'}_{'pt' if is_part else 'up'}_{'s' if is_sess else 'p'}"] += 1
                    act_u = max(int(la_u or 0), int(up_u or 0))
                    b["max_active_us"] = max(b["max_active_us"], act_u)
                    b["max_update_us"] = max(b["max_update_us"], int(up_u or 0))

            ls_by_cid, ts_by_cid = read_gecko_profile_local_storage(gp.path)
            for cid, orig_map in ls_by_cid.items():
                for orig_url, kv in orig_map.items():
                    ohost = (urllib.parse.urlsplit(orig_url).hostname or "").lower()
                    bd = compute_base_domain(ohost)
                    if not bd:
                        continue
                    b = _bucket(bd)
                    b["hosts"].add(ohost)
                    b["profiles"].add(gp.name)
                    b["ls_origins"].add(orig_url)
                    for k_name in kv:
                        b["ls_seen_keys"].add((orig_url, str(k_name)))
                        if is_likely_auth_local_storage_key(k_name):
                            b["ls_auth_keys"].add(k_name)
                    b["ls_keys_total"] = len(b["ls_seen_keys"])
                    ots = ts_by_cid.get(cid, {}).get(orig_url, 0)
                    b["max_active_us"] = max(b["max_active_us"], ots)
                    b["max_update_us"] = max(b["max_update_us"], ots)

            fb_by_cid, fb_ts_cid = read_gecko_profile_firebase_auth(gp.path)
            for cid, orig_map in fb_by_cid.items():
                for orig_url, recs in orig_map.items():
                    ohost = (urllib.parse.urlsplit(orig_url).hostname or "").lower()
                    bd = compute_base_domain(ohost)
                    if not bd:
                        continue
                    b = _bucket(bd)
                    b["hosts"].add(ohost)
                    b["profiles"].add(gp.name)
                    for fk in recs:
                        if fk.startswith("firebase:authUser:"):
                            b["idb_auth_keys"].add("firebase:authUser")
                    fts = fb_ts_cid.get(cid, {}).get(orig_url, 0)
                    b["max_active_us"] = max(b["max_active_us"], fts)
                    b["max_update_us"] = max(b["max_update_us"], fts)

    present_bds = {bd for bd, inf in grouped.items() if (inf["persistent"] + inf["session"] + inf["ls_keys_total"] + len(inf["idb_auth_keys"])) > 0}
    catalog: List[SiteCatalogEntry] = []
    for bd, info in grouped.items():
        if (info["persistent"] + info["session"] + info["ls_keys_total"] + len(info["idb_auth_keys"])) == 0:
            continue
        z_st = t_ck_stats.get(bd)
        z_cnt = z_st[0] if z_st else 0
        z_max = z_st[1] if z_st else 0
        auth_ck = sorted(info["auth_names"])
        ls_ak = sorted(info["ls_auth_keys"])
        idb_ak = sorted(info["idb_auth_keys"])
        has_auth = bool(auth_ck or ls_ak or idb_ak)
        is_trk = (bd in PURE_TRACKER_BASE_DOMAINS) and not has_auth and info["ls_keys_total"] == 0
        t1, t2 = get_sso_companion_domains(bd)
        catalog.append(
            SiteCatalogEntry(
                base_domain=bd,
                hosts=sorted(info["hosts"]),
                arc_profiles=sorted(info["profiles"]),
                persistent_count=info["persistent"],
                session_count=info["session"],
                partitioned_count=info["partitioned"],
                expired_count=info["expired"],
                cookie_names=(auth_ck + sorted(info["names"] - info["auth_names"]))[:40],
                auth_cookie_names=auth_ck[:20],
                has_auth_signal=has_auth,
                is_tracker_domain=is_trk,
                last_active_ms=info["max_active_us"] // 1000,
                zen_existing_count=z_cnt,
                arc_has_newer=(info["max_update_us"] > z_max) if z_cnt > 0 else True,
                ls_origins=sorted(info["ls_origins"]),
                ls_key_count=info["ls_keys_total"],
                ls_auth_keys=ls_ak[:20],
                zen_ls_key_count=t_ls_counts.get(bd, 0),
                is_dbsc_risk=bool(info["has_psidts"] and (bd in ("google.com", "youtube.com") or bd.startswith("google."))),
                waf_cookie_count=info["waf_count"],
                idb_auth_keys=idb_ak,
                zen_idb_exists=(bd in t_fb_bds),
                sso_linked_domains=[d for d in t1 if d in present_bds],
                sso_optional_domains=[d for d in t2 if d in present_bds],
                non_waf_unpart_persistent_count=info["nw_up_p"],
                non_waf_unpart_session_count=info["nw_up_s"],
                non_waf_part_persistent_count=info["nw_pt_p"],
                non_waf_part_session_count=info["nw_pt_s"],
                waf_unpart_persistent_count=info["wf_up_p"],
                waf_unpart_session_count=info["wf_up_s"],
                waf_part_persistent_count=info["wf_pt_p"],
                waf_part_session_count=info["wf_pt_s"],
            )
        )
    catalog.sort(key=lambda e: (0 if e.has_auth_signal else 1, 1 if e.is_tracker_domain else 0, -(e.persistent_count + e.session_count + e.ls_key_count), -e.last_active_ms, e.base_domain))
    return catalog


# ---------------------------------------------------------------------------
# Universal 4-Way Extension + Configuration Discovery, Matcher & Migrator
# ---------------------------------------------------------------------------

import uuid
import zipfile

# (canonical_name, (crx_ids...), gecko_id, amo_slug)
KNOWN_CROSS_BROWSER_EXTENSIONS: Tuple[Tuple[str, Tuple[str, ...], Optional[str], Optional[str]], ...] = (
    ("Violentmonkey", ("jinjaccalgkegednnccohejagnlnfdag", "opokoaglpekkimldnlggpoagmjegichg"), "{aecec67f-0d10-4fa7-b7c7-609a2db280cf}", "violentmonkey"),
    ("Tampermonkey", ("dhdgffkkebhmkfjojejmpbldmpobfkfo", "gcalenpjmijncebpfijmoaglllgpjagf"), "firefox@tampermonkey.net", "tampermonkey"),
    ("Stylus", ("clngdbkpkpeebahjckkjfobafhncgmne",), "{7a7a4a92-a2a0-41d1-9fd7-1e92480d612d}", "styl-us"),
    ("Stylebot", ("oiaejidbmkiecgbjeifoejpgmdaleoha",), "{52bda3fd-dc48-4b3d-a7b9-58af57879f1e}", "stylebot-web"),
    ("uBlock Origin", ("cjpalhdlnbpafiamejdnhcphjbkeiagm", "blockjmkbacgjkknlgpkjjiijinjdanf"), "uBlock0@raymondhill.net", "ublock-origin"),
    ("uBlock Origin Lite", ("ddkjiahejlhfcafbddmgiahcphecmpfh",), "uBOLite@raymondhill.net", "ublock-origin-lite"),
    ("AdGuard AdBlocker", ("bgnkhhnnamicmpeenaelnjfhikgbkllg",), "adguardadblocker@adguard.com", "adguard-adblocker"),
    ("AdGuard Browser Assistant", ("fbohpolgemkbfphodcfgnpjcmedcjhpn",), "browserassistant@adguard.com", "adguard-browser-assistant"),
    ("Bitwarden Password Manager", ("nngceckbapebfimnlniiiahkandclblb",), "{446900e4-71c2-419f-a6a7-df9c091e268b}", "bitwarden-password-manager"),
    ("1Password", ("aeblfdkhhhdcdjpifhhbdiojplfjncoa",), "{d634138d-c276-4fc8-924b-40a0ea21d284}", "1password-x-password-manager"),
    ("KeePassXC-Browser", ("oboonakemofpalcgghocfoadofidjkkk",), "keepassxc-browser@keepassxc.org", "keepassxc-browser"),
    ("Dark Reader", ("eimadpbcbfnmbkopoojfekhnkhdbieeh",), "addon@darkreader.org", "darkreader"),
    ("Vimium", ("dbepggeogbaibhgnhhndojpepiihcmeb",), "{d7742d87-e61d-4b78-b8a1-b469842139fa}", "vimium-ff"),
    ("Vimium C", ("hfjbmagddngcpeloejdejnfgbamkjaeg",), "vimium-c@gdh1995.cn", "vimium-c"),
    ("Surfingkeys", ("gfbliohnnapiefjpjlpjnehglfpaknnc",), None, "surfingkeys_ff"),
    ("Immersive Translate", ("bpoadfkcbjbfhfodiogcnhhhpibjhbnh",), None, "immersive-translate"),
    ("Kagi Translate", ("alblebhaoakdgapamjdifdfnaicpnklm",), "{bd6be57d-91d7-41d2-b61d-3ba20f7942e5}", "kagi-translate"),
    ("DeepL Translate", ("cofdbpoegempjloogbagkncekinflcnj",), None, "deepl-translate"),
    ("欧路翻译", ("djbfechcnkppbknmlhfcaoifgnicolin",), "{20c4c749-556c-4659-8827-16dfaf0601f9}", None),
    ("Read Frog", ("modkelfkcfjpgbfmnbnllalkiogfofhb",), "{bd311a81-4530-4fcc-9178-74006155461b}", "read-frog-open-ai-translator"),
    ("Saladict", ("cdonnmffkdaoajfknoeeecmchibpmkmg",), "ext-saladict@crimx.com", "ext-saladict"),
    ("SponsorBlock", ("mnjggcdmjocbbbhaepdhchncahnbgone",), "sponsorBlocker@ajay.app", "sponsorblock"),
    ("小电视空降助手", ("eaoelafamejbnggahofapllmfhlhajdd",), "{a5d2d894-e83a-4cee-b842-0a5f1cb85ee9}", "小电视空降助手"),
    ("DeArrow", ("enamippconapkdmgfgjchkhakpfinmaj",), "deArrow@ajay.app", "dearrow"),
    ("Return YouTube Dislike", ("gebbhagfogifgggkldgodflihgfeippi",), "{762f9885-5a13-4abd-9c77-433dcd38b8fd}", "return-youtube-dislikes"),
    ("Thumbnail Rating Bar for YouTube", ("cmlddjbnoehmihdmfhaacemlpgfbpoeb",), "{75ae8986-4c3e-4a52-a256-f8496f6a1fa8}", "youtube-thumbnail-rating-bar"),
    ("Enhancer for YouTube", ("ponfpcnoihfmfllpaingbgckeeldkhle",), "enhancerforyoutube@maximerf.addons.mozilla.org", "enhancer-for-youtube"),
    ("UnTrap for YouTube", ("enboaomnljigfhfjfoalacienlhjlfil",), "{2662ff67-b302-4363-95f3-b050218bd72c}", "untrap-for-youtube"),
    ("YouTube Anti Translate", ("ndpmhjnlfkgfalaieeneneenijondgag",), "youtube-anti-translate-mv3@namakeingo.co.uk", "youtube-anti-translate"),
    ("BiliScope", ("ekmbchepcdggpcbdpjpijphjiiiimfga",), "{7da5011d-0496-4632-8408-e0da16b8c59f}", None),
    ("pakku", ("jklfcpboamajpiikgkbjcnnnnooefbhh",), "{646d57f4-d65c-4f0d-8e80-5800b92cfdaa}", "pakkujs"),
    ("BewlyBewly", ("bbbiejemhfihiooipfcjmjmbfdmobobp",), None, "bewlybewly"),
    ("BewlyCat", ("oopkfefbgecikmfbbapnlpjidoomhjpl",), None, "bewlycat"),
    ("LinuxDo Scripts", ("fbgblmjbeebanackldpbmpacppflgmlj",), "{d4088d49-04d5-4f7c-aa50-a1b10aa5b07f}", None),
    ("Voyager", ("iifacdnjakkhjjiengaffnegbndgingi",), "gemini-voyager@nagi-ovo", "gemini-voyager"),
    ("Anything Copilot", ("lilckelmopbcffmglfmfhelaajhjpcff",), "@anythingcopilot", "anything-copilot"),
    ("ZeroOmega", ("pfnededegaaopdmhkdmcofjmoldfiped",), "suziwen1@gmail.com", "zeroomega"),
    ("Header Editor", ("eningockdidmgiojffjmkdblpjocbhgh",), "headereditor-amo@addon.firefoxcn.net", "header-editor"),
    ("Refined GitHub", ("hlepfoohegkhhmjieoechaddaejaokhf",), "{a4c4eda4-fb84-4a84-b4a1-f7c1cbf2a1ad}", "refined-github-"),
    ("SingleFile", ("mpiodijhokgodhhofbcjdecpffjipkle",), "{531906d3-e22f-4a6c-a102-8057b88a1a63}", "single-file"),
    ("Privacy Badger", ("pkehgijcmpdhfbdbbnkijodmdjhbjlgp",), "jid1-MnnxcxisBPnSXQ@jetpack", "privacy-badger17"),
    ("ClearURLs", ("lckanjgmijmafbedllaakclkaicjfmnk",), "{74145f27-f039-47ce-a470-a662b129930a}", "clearurls"),
    ("Decentraleyes", ("ldpochfccmkkmhdbclfhpagapcfdljkj",), "jid1-BoFifL9Vbdl2zQ@jetpack", "decentraleyes"),
    ("Consent-O-Matic", ("mdjildafknihdffpkfmmpnpoiajfjnjd",), "gdpr@cavi.au.dk", "consent-o-matic"),
    ("Cookie-Editor", ("hlkenndednhfkekhgcdicdfddnkalmdm",), "cookie-editor@cookie-editor.com", "cookie-editor"),
    ("uBlacklist", ("pncfbmialoiaghdehhbnbhkkgmjanfhe",), "@ublacklist", "ublacklist"),
    ("Complexity", ("ffppmilmeaekegkpckebkeahjgmhggpj",), "complexity@ngocdg", None),
    ("Tweeks", ("fmkancpjcacjodknfjcpmgkccbhedkhc",), "tweeks@tweeks.io", None),
    ("vCaptions", ("bciglihaegkdhoogebcdblfhppoilclp",), "firefox-addon@vcaptions.com", None),
    ("VideoSeek", ("fjcpmfaddpkbhganaagemnolpgildlha",), "{90a42fe1-2c8f-403b-9b67-5fd245886b64}", None),
    ("Peek Pop", ("fjllepdpgikphekgbinhpdkalliiejdh",), "drag_to_privew@uxer", None),
    ("ChatGPTBox", ("eobbhoofkanlmddnplfhnmkfbnlhpbbo",), "{b764208e-0a98-436d-a599-c1baa044f829}", None),
    ("FetchV", ("nfmmmhanepmpifddlkkmihkalkoekpfd",), "{de4d9966-d5e8-4e90-a2a1-9d73a0f7787d}", None),
    ("Scouter", ("mncfcjnabpfoagocanfjglfcpmmnkicb",), "scouter@dabing.com", None),
    ("React Developer Tools", ("fmkadmapgofadopljbjfkapdkoienihi",), "@react-devtools", "react-devtools"),
    ("Vue.js devtools", ("nhdogjmejiglipccpnnnanhbledajbpd",), None, "vue-js-devtools"),
    ("Redux DevTools", ("lmhkpmbekcpmknklioeibfkpmmfibljd",), None, "reduxdevtools"),
    ("Ghostery", ("mlomiejdfkolichcflejclcbmpeaniij",), "firefox@ghostery.com", "ghostery"),
    ("Wappalyzer", ("gppongmhjkpfnbhagpmjfkannfbllamg",), "wappalyzer@crunchlabz.com", "wappalyzer"),
    ("Augmented Steam", ("dnhpnfgdlenaccegplpojghhmaamnnfp",), None, "augmented-steam"),
    ("Buster", ("mpbjkejclgfgadiemmefgebjfooflfhl",), None, "buster-captcha-solver"),
    ("LeechBlock NG", ("blaaajhemilngeeffpbfkdjjoefldkok",), "leechblockng@proginosko.com", "leechblock-ng"),
    ("Tabliss", ("hipekcciheckooncpjeljhnekcoolahp",), None, "tabliss"),
    ("Octotree", ("bkhaagjahfmjljalopjnoealnfndnagc",), None, "octotree"),
    ("Gitako", ("giljefjcheohhamkjphiebfjnlphnokk",), None, "gitako-github-file-tree"),
    ("LanguageTool", ("oldceeleldhonbafppcapldpdifcinji",), "languagetool-webextension@languagetool.org", "languagetool"),
    ("Todoist", ("jldhpllghnbhlbpcmnajkpdmadaolakh",), "support@todoist.com", "todoist"),
    ("Obsidian Web Clipper", ("cnjifjpddelmedmihgijeibhnjfabmlf",), None, "web-clipper-obsidian"),
    ("Zotero Connector", ("ekhagklcjbdpajgpjgmbionohlpdbjgc",), "zotero@chnm.gmu.edu", None),
)

_CHROMIUM_INTERNAL_COMPONENT_IDS: Set[str] = {
    "ahfgeienlihckogmohjhadlkjgocpleb",  # Web Store
    "mhjfbmdgcfjbbpaeojofohoefgiehjai",  # PDF Viewer
    "admccjkmockfdflocgggjfgdacdodkdf",  # Arc internal
    "fjgncogppolhfdpijihbpfmeohpaadpc",  # Helium Web Store helper
    "jfnekidfgkhnfagaabpddmioknbjglgp",  # Helium internal
    "nmmhkkegccagdldgiimedpiccmgmieda",  # Chrome Web Store Payments
    "pkedcjkdefgpdelpbcmbmeomcjbeemfm",  # Chrome Media Router
}

_GECKO_BUILTIN_SUFFIXES: Tuple[str, ...] = (
    "@mozilla.org",
    "@mozilla.com",
    "@search.mozilla.org",
    "@shield.mozilla.org",
    "@pioneer.mozilla.org",
)


_GENERIC_EXT_NAME_STEMS: Set[str] = {
    "aisidebar", "newtab", "translator", "translate", "adblock", "adblocker",
    "chatgpt", "claude", "gemini", "darkmode", "vpn", "proxy", "sidebar",
    "bookmarks", "notes", "reader", "downloader", "videodownloader",
    "youtube", "bilibili", "github", "extension", "assistant", "copilot",
}


def _normalize_ext_full_name(raw_name: str) -> str:
    s = (raw_name or "").strip().lower()
    for ch in ("™", "®", "©"):
        s = s.replace(ch, "")
    s = re.sub(r"\s*[-–—|｜:：]\s*(mv[23]|for\s+(chrome|firefox|edge|chromium|arc|zen))\s*$", "", s, flags=re.IGNORECASE)
    return re.sub(r"[^0-9a-z\u4e00-\u9fff]+", "", s)


def _normalize_ext_match_name(raw_name: str) -> str:
    full_norm = _normalize_ext_full_name(raw_name)
    s = (raw_name or "").strip().lower()
    for ch in ("™", "®", "©"):
        s = s.replace(ch, "")
    s = re.sub(r"\s*[-–—|｜:：]\s*(mv[23]|for\s+(chrome|firefox|youtube).*|ai\s+.*|skip\s+.*|block\s+.*)$", "", s, flags=re.IGNORECASE)
    head = re.split(r"\s+-\s+|\s*[—–|｜:：]\s*", s)[0].strip()
    if len(head) >= 3:
        stem = re.sub(r"[^0-9a-z\u4e00-\u9fff]+", "", head)
        has_cjk = bool(re.search(r"[\u4e00-\u9fff]", stem))
        if stem and stem not in _GENERIC_EXT_NAME_STEMS and (len(stem) >= 5 or (has_cjk and len(stem) >= 3)):
            return stem
    return "" if full_norm in _GENERIC_EXT_NAME_STEMS else full_norm


def _normalize_ext_homepage(raw_url: str) -> str:
    u = (raw_url or "").strip().lower()
    if not u.startswith(("http://", "https://")):
        return ""
    sp = urllib.parse.urlsplit(u)
    host = (sp.hostname or "").lower()
    if host.startswith("www."):
        host = host[4:]
    if not host or host in ("chrome.google.com", "chromewebstore.google.com", "addons.mozilla.org", "microsoftedge.microsoft.com"):
        return ""
    path = sp.path.rstrip("/")
    if host == "github.com":
        parts = [p for p in path.split("/") if p]
        if len(parts) >= 2:
            return f"github.com/{parts[0]}/{parts[1]}"
        return ""
    return f"{host}{path}"


_CRX_TO_KNOWN_EXT: Dict[str, Tuple[str, Tuple[str, ...], Optional[str], Optional[str]]] = {}
_GECKO_TO_KNOWN_EXT: Dict[str, Tuple[str, Tuple[str, ...], Optional[str], Optional[str]]] = {}
_NORM_NAME_TO_KNOWN_EXT: Dict[str, Tuple[str, Tuple[str, ...], Optional[str], Optional[str]]] = {}
for _k_entry in KNOWN_CROSS_BROWSER_EXTENSIONS:
    _k_nm, _k_crxs, _k_gid, _k_slug = _k_entry
    for _cid in _k_crxs:
        _CRX_TO_KNOWN_EXT[_cid.lower()] = _k_entry
    if _k_gid:
        _GECKO_TO_KNOWN_EXT[_k_gid.lower()] = _k_entry
    _nn = _normalize_ext_match_name(_k_nm)
    if _nn and _nn not in _NORM_NAME_TO_KNOWN_EXT:
        _NORM_NAME_TO_KNOWN_EXT[_nn] = _k_entry


@dataclasses.dataclass
class ExtensionCatalogEntry:
    ext_key: str
    name: str
    version: str
    source_engine: str
    source_id: str
    source_profiles: List[str]
    enabled: bool
    is_unpacked: bool
    homepage_url: str
    description: str
    target_engine: str
    target_id: Optional[str]
    amo_slug: Optional[str]
    match_source: str
    install_mode: str
    install_label: str
    target_installed: bool
    target_enabled: bool
    storage_local_count: int
    storage_sync_count: int
    ext_ls_count: int
    idb_databases: List[str]
    idb_item_count: int
    sample_keys: List[str]
    has_config: bool
    can_migrate: bool
    allow_incognito: bool = False
    pinned: bool = False


def decompress_snappy_framed(buf: bytes, *, max_output_bytes: int = 64 * 1024 * 1024) -> bytes:
    """Decompress Snappy Framing Format (`0xff 0x06 0x00 0x00 sNaPpY`) with masked CRC-32C validation."""
    out = bytearray()
    pos = 0
    n = len(buf)
    while pos < n:
        if pos + 4 > n:
            raise ValueError("Truncated Snappy frame header")
        ctype = buf[pos]
        clen = buf[pos + 1] | (buf[pos + 2] << 8) | (buf[pos + 3] << 16)
        pos += 4
        if pos + clen > n:
            raise ValueError("Truncated Snappy frame chunk")
        chunk = buf[pos : pos + clen]
        pos += clen
        if ctype == 0xFF:
            if chunk != b"sNaPpY":
                raise ValueError("Invalid Snappy stream identifier magic")
            continue
        if ctype in (0x00, 0x01):
            if len(chunk) < 4:
                raise ValueError("Truncated Snappy data frame")
            exp_crc = struct.unpack_from("<I", chunk, 0)[0]
            raw_part = snappy_decompress(chunk[4:]) if ctype == 0x00 else chunk[4:]
            if leveldb_masked_crc32c(raw_part) != exp_crc:
                raise ValueError("Snappy frame CRC-32C mismatch")
            if len(out) + len(raw_part) > max_output_bytes:
                raise ValueError("Snappy framed stream exceeds maximum allowed uncompressed size")
            out.extend(raw_part)
        elif 0x80 <= ctype <= 0xFD:
            raise ValueError(f"Unsupported unskippable Snappy frame chunk {ctype:#x}")
    return bytes(out)


def decode_gecko_idb_key(buf: bytes) -> Any:
    import math
    if not buf:
        return ""
    t = buf[0]
    if t == 0x30:
        chars: List[str] = []
        pos = 1
        n = len(buf)
        while pos < n:
            b0 = buf[pos]
            if (b0 & 0x80) == 0:
                chars.append(chr(max(0, b0 - 1)))
                pos += 1
            elif (b0 & 0xC0) == 0x80:
                b1 = buf[pos + 1] if pos + 1 < n else 0
                c = ((b0 << 8) | b1) & 0x3FFF
                chars.append(chr(c + 0x7F))
                pos += 2
            else:
                b1 = buf[pos + 1] if pos + 1 < n else 0
                b2 = buf[pos + 2] if pos + 2 < n else 0
                c = ((b0 << 16) | (b1 << 8) | b2) & 0x3FFFFF
                chars.append(chr(c >> 6))
                pos += 3
        return "".join(chars)
    if t == 0x10 and len(buf) <= 9:
        padded = (buf[1:] + b"\x00" * 8)[:8]
        u = struct.unpack(">Q", padded)[0]
        if u & 0x8000000000000000:
            u ^= 0x8000000000000000
        else:
            u = (~u) & 0xFFFFFFFFFFFFFFFF
        f = struct.unpack(">d", struct.pack(">Q", u))[0]
        if not math.isfinite(f):
            return None
        return int(f) if f == int(f) else f
    return buf.hex()


def decode_spidermonkey_structured_clone(buf: bytes) -> Any:
    """Pure-Python decoder for SpiderMonkey Structured Clone (`JSStructuredCloneReader`, v9+)."""
    import base64
    import math
    n = len(buf)
    if n < 8:
        raise ValueError("Truncated SpiderMonkey StructuredClone buffer")
    pos = 0
    _, t0 = struct.unpack_from("<II", buf, 0)
    if t0 == SCTAG_HEADER:
        pos = 8
    refs: List[Any] = []

    def _read_pair() -> Tuple[int, int]:
        nonlocal pos
        if pos + 8 > n:
            raise ValueError("Truncated SpiderMonkey structured clone pair")
        data, tag = struct.unpack_from("<II", buf, pos)
        pos += 8
        return tag, data

    def _read_str(data: int) -> str:
        nonlocal pos
        is_l1 = bool(data & 0x80000000)
        ln = data & 0x7FFFFFFF
        blen = ln if is_l1 else ln * 2
        padded = (blen + 7) & ~7
        if pos + padded > n:
            raise ValueError("Truncated SpiderMonkey string")
        raw_s = buf[pos : pos + blen]
        pos += padded
        return raw_s.decode("latin-1") if is_l1 else raw_s.decode("utf-16-le", errors="surrogatepass")

    def _dec(depth: int = 0) -> Any:
        nonlocal pos
        if depth > 128:
            raise ValueError("Exceeded maximum SpiderMonkey StructuredClone nesting depth")
        if pos + 8 > n:
            raise ValueError("Unexpected EOF in SpiderMonkey StructuredClone")
        raw8 = buf[pos : pos + 8]
        data, tag = struct.unpack_from("<II", raw8, 0)
        if tag <= SCTAG_FLOAT_MAX:
            pos += 8
            val_f = struct.unpack("<d", raw8)[0]
            if not math.isfinite(val_f):
                return None
            if val_f.is_integer() and -9007199254740991 <= val_f <= 9007199254740991:
                return int(val_f)
            return val_f
        pos += 8
        if tag in (SCTAG_NULL, SCTAG_UNDEFINED):
            return None
        if tag == SCTAG_BOOLEAN:
            return bool(data)
        if tag == SCTAG_INT32:
            return struct.unpack("<i", struct.pack("<I", data))[0]
        if tag == SCTAG_STRING:
            return _read_str(data)
        if tag in (0xFFFF0005, 0xFFFF000C):  # SCTAG_DATE_OBJECT / SCTAG_NUMBER_OBJECT
            if pos + 8 > n:
                raise ValueError("Truncated SpiderMonkey Date/Number object")
            d_val = struct.unpack_from("<d", buf, pos)[0]
            pos += 8
            out_num: Any = None if not math.isfinite(d_val) else (int(d_val) if (tag == 0xFFFF0005 and d_val.is_integer() and -9007199254740991 <= d_val <= 9007199254740991) else d_val)
            refs.append(out_num)
            return out_num
        if tag == 0xFFFF0006:  # SCTAG_REGEXP_OBJECT
            r_slot = len(refs)
            refs.append("")
            st_tag, d_s = _read_pair()
            if st_tag != SCTAG_STRING:
                raise ValueError("Invalid SpiderMonkey RegExp source tag")
            rx_s = _read_str(d_s)
            refs[r_slot] = rx_s
            return rx_s
        if tag == SCTAG_ARRAY_OBJECT:
            arr: List[Any] = []
            refs.append(arr)
            while True:
                kt, kd = _read_pair()
                if kt == SCTAG_END_OF_KEYS:
                    break
                if kt == SCTAG_STRING:
                    _ = _read_str(kd)
                    _ = _dec(depth + 1)
                elif kt == SCTAG_INT32:
                    idx_i = struct.unpack("<i", struct.pack("<I", kd))[0]
                    item_val = _dec(depth + 1)
                    if 0 <= idx_i < 1_000_000:
                        while len(arr) < idx_i:
                            arr.append(None)
                        if idx_i == len(arr):
                            arr.append(item_val)
                        else:
                            arr[idx_i] = item_val
                else:
                    _ = _dec(depth + 1)
            return arr
        if tag == SCTAG_OBJECT_OBJECT:
            obj: Dict[str, Any] = {}
            refs.append(obj)
            while True:
                kt, kd = _read_pair()
                if kt == SCTAG_END_OF_KEYS:
                    break
                if kt == SCTAG_STRING:
                    k_str = _read_str(kd)
                elif kt == SCTAG_INT32:
                    k_str = str(struct.unpack("<i", struct.pack("<I", kd))[0])
                else:
                    k_str = str(kd)
                obj[k_str] = _dec(depth + 1)
            return obj
        if tag == 0xFFFF0009:  # SCTAG_ARRAY_BUFFER_OBJECT_V4
            blen = data & 0x7FFFFFFF
            padded = (blen + 7) & ~7
            if pos + padded > n:
                raise ValueError("Truncated SpiderMonkey ArrayBuffer v4")
            b64_v = base64.b64encode(buf[pos : pos + blen]).decode("ascii")
            pos += padded
            refs.append(b64_v)
            return b64_v
        if tag == 0xFFFF000A:  # SCTAG_BOOLEAN_OBJECT
            bv = bool(data)
            refs.append(bv)
            return bv
        if tag == 0xFFFF000B:  # SCTAG_STRING_OBJECT
            s_slot = len(refs)
            refs.append("")
            st_tag, d_s = _read_pair()
            if st_tag != SCTAG_STRING:
                raise ValueError("Invalid SpiderMonkey StringObject payload tag")
            sv = _read_str(d_s)
            refs[s_slot] = sv
            return sv
        if tag == 0xFFFF000D:  # SCTAG_BACK_REFERENCE_OBJECT
            if 0 <= data < len(refs):
                return refs[data]
            raise ValueError(f"Invalid SpiderMonkey backreference index {data}")
        if tag == 0xFFFF0011:  # SCTAG_MAP_OBJECT
            mp: Dict[str, Any] = {}
            refs.append(mp)
            while True:
                if pos + 8 > n:
                    raise ValueError("Truncated SpiderMonkey Map")
                _, pk_t = struct.unpack_from("<II", buf, pos)
                if pk_t == SCTAG_END_OF_KEYS:
                    pos += 8
                    break
                mk = _dec(depth + 1)
                mv = _dec(depth + 1)
                mp[str(mk)] = mv
            return mp
        if tag == 0xFFFF0012:  # SCTAG_SET_OBJECT
            st_list: List[Any] = []
            refs.append(st_list)
            while True:
                if pos + 8 > n:
                    raise ValueError("Truncated SpiderMonkey Set")
                _, pk_t = struct.unpack_from("<II", buf, pos)
                if pk_t == SCTAG_END_OF_KEYS:
                    pos += 8
                    break
                st_list.append(_dec(depth + 1))
            return st_list
        if tag == 0xFFFF001D:  # SCTAG_BIGINT
            neg = bool(data & 0x80000000)
            length_u32 = data & 0x7FFFFFFF
            blen = length_u32 * 8
            if pos + blen > n:
                raise ValueError("Truncated SpiderMonkey BigInt")
            mag = int.from_bytes(buf[pos : pos + blen], "little") if blen > 0 else 0
            pos += blen
            return -mag if neg else mag
        if tag == 0xFFFF001E:  # SCTAG_ARRAY_BUFFER_OBJECT (v9+)
            if pos + 8 > n:
                raise ValueError("Truncated SpiderMonkey ArrayBuffer length")
            blen = struct.unpack_from("<Q", buf, pos)[0]
            pos += 8
            padded = (blen + 7) & ~7
            if pos + padded > n:
                raise ValueError("Truncated SpiderMonkey ArrayBuffer payload")
            b64_v = base64.b64encode(buf[pos : pos + blen]).decode("ascii")
            pos += padded
            refs.append(b64_v)
            return b64_v
        raise ValueError(f"Unsupported SpiderMonkey structured clone tag {tag:#x}")

    return _dec()

def _resolve_chromium_i18n_string(ext_ver_dir: Path, manifest: Dict[str, Any], raw_val: Any) -> str:
    s = str(raw_val or "").strip()
    if not (s.startswith("__MSG_") and s.endswith("__") and len(s) > 8):
        return s
    msg_key = s[6:-2].lower()
    locales_root = ext_ver_dir / "_locales"
    if not locales_root.is_dir():
        return s
    candidates: List[Path] = []
    def_loc = str(manifest.get("default_locale") or "").strip()
    for loc in (def_loc, "zh_CN", "zh", "en", "en_US"):
        if loc and (locales_root / loc / "messages.json").is_file():
            candidates.append(locales_root / loc / "messages.json")
    try:
        for p in sorted(locales_root.glob("*/messages.json")):
            if p not in candidates:
                candidates.append(p)
    except OSError:
        pass
    for mf in candidates[:6]:
        try:
            msgs = json.loads(mf.read_text(encoding="utf-8", errors="replace"))
            if isinstance(msgs, dict):
                for k, v in msgs.items():
                    if k.lower() == msg_key and isinstance(v, dict) and v.get("message"):
                        return str(v["message"]).strip()
        except Exception:
            continue
    return s


def _summarize_chromium_leveldb_json_dir(ldb_dir: Path) -> Tuple[int, List[str]]:
    if not ldb_dir.is_dir():
        return 0, []
    try:
        files = [f for f in ldb_dir.iterdir() if f.is_file() and f.name != "LOCK"]
        if not files:
            return 0, []
        sig = (
            len(files),
            max(int(f.stat().st_mtime_ns) for f in files),
            sum(int(f.stat().st_size) for f in files),
        )
    except OSError:
        return 0, []
    cache_key = str(ldb_dir)
    with _CACHE_LOCK:
        cached = _EXT_STORAGE_SUMMARY_CACHE.get(cache_key)
        if cached is not None and cached[0] == sig:
            return int(cached[1]), list(cached[2])
    try:
        kv = _read_all_leveldb_live_entries(ldb_dir)
        keys_decoded = sorted(k.decode("utf-8", errors="replace") for k in kv.keys())
        res = (len(keys_decoded), keys_decoded[:12])
        with _CACHE_LOCK:
            if len(_EXT_STORAGE_SUMMARY_CACHE) >= 512:
                _EXT_STORAGE_SUMMARY_CACHE.clear()
            _EXT_STORAGE_SUMMARY_CACHE[cache_key] = (sig, res[0], res[1])
        return res
    except Exception:
        return 0, []


def _summarize_chromium_ext_idb(profile_dir: Path, crx_id: str) -> Tuple[List[str], int]:
    ldb_dir = profile_dir / "IndexedDB" / f"chrome-extension_{crx_id}_0.indexeddb.leveldb"
    if not ldb_dir.is_dir():
        return [], 0
    cache_key = f"idb::{ldb_dir}"
    try:
        files = [f for f in ldb_dir.iterdir() if f.is_file() and f.name != "LOCK"]
        if not files:
            return [], 0
        sig = (len(files), max(int(f.stat().st_mtime_ns) for f in files), sum(int(f.stat().st_size) for f in files))
    except OSError:
        return [], 0
    with _CACHE_LOCK:
        cached = _EXT_STORAGE_SUMMARY_CACHE.get(cache_key)
        if cached is not None and cached[0] == sig:
            return list(cached[1]), int(cached[2])
    try:
        kv = _dump_idb_leveldb_live_records(ldb_dir)
        db_id_to_name: Dict[int, str] = {}
        db_counts: Dict[int, int] = {}
        for k, v in kv.items():
            try:
                dbid, osid, idxid, pos = _decode_idb_key_prefix(k, 0)
                if dbid == 0 and osid == 0 and idxid == 0 and pos < len(k) and k[pos] == 201:
                    _, p2 = _read_idb_utf16be_with_len(k, pos + 1)
                    dbn, _ = _read_idb_utf16be_with_len(k, p2)
                    did = int.from_bytes(v, "little") if (v and len(v) <= 8) else 0
                    if dbn:
                        db_id_to_name[did or (len(db_id_to_name) + 1)] = dbn
                elif dbid > 0 and osid >= 1 and idxid == 1:
                    db_counts[dbid] = db_counts.get(dbid, 0) + 1
            except Exception:
                continue
        total_items = sum(db_counts.values())
        labels: List[str] = []
        if db_id_to_name:
            for did, nm in sorted(db_id_to_name.items()):
                cnt = db_counts.get(did, 0)
                labels.append(f"{nm} ({cnt})" if cnt else nm)
        elif total_items > 0:
            labels.append(f"IDB ({total_items})")
        with _CACHE_LOCK:
            _EXT_STORAGE_SUMMARY_CACHE[cache_key] = (sig, labels, total_items)
        return labels, total_items
    except Exception:
        return [], 0


_VALID_WEBEXT_ORIGIN_RE = re.compile(r"^(?:<all_urls>|(?:https?|\*|ws|wss|file|ftp)://[^\s]+)$", re.IGNORECASE)


def _gecko_make_widget_id(addon_id: str) -> str:
    return re.sub(r"[^a-z0-9_-]", "_", (addon_id or "").strip().lower())


def _extract_manifest_origin_patterns(mf: Dict[str, Any]) -> List[str]:
    origins: Set[str] = set()
    for key in ("host_permissions", "permissions"):
        vals = mf.get(key)
        if isinstance(vals, list):
            for v in vals:
                if isinstance(v, str) and _VALID_WEBEXT_ORIGIN_RE.match(v.strip()):
                    origins.add(v.strip())
    cs_list = mf.get("content_scripts")
    if isinstance(cs_list, list):
        for cs in cs_list:
            if isinstance(cs, dict) and isinstance(cs.get("matches"), list):
                for m in cs["matches"]:
                    if isinstance(m, str) and _VALID_WEBEXT_ORIGIN_RE.match(m.strip()):
                        origins.add(m.strip())
    return sorted(origins)


def _read_gecko_extension_preferences(profile_dir: Path) -> Dict[str, Dict[str, Any]]:
    ep_p = profile_dir / "extension-preferences.json"
    if not ep_p.is_file():
        return {}
    try:
        d = json.loads(ep_p.read_text(encoding="utf-8", errors="replace"))
        if isinstance(d, dict):
            return {str(k): dict(v) for k, v in d.items() if isinstance(v, dict)}
    except Exception:
        pass
    return {}


def _read_gecko_pinned_widget_ids(profile_dir: Path) -> Set[str]:
    prefs_p = profile_dir / "prefs.js"
    if not prefs_p.is_file():
        return set()
    try:
        for line in prefs_p.read_text(encoding="utf-8", errors="replace").splitlines():
            if 'user_pref("browser.uiCustomization.state",' in line:
                s = line.find('", "')
                e = line.rfind('");')
                if s != -1 and e != -1 and e > s + 3:
                    inner = json.loads(line[s + 3 : e + 1])
                    parsed = json.loads(inner)
                    nav = ((parsed.get("placements") or {}).get("nav-bar") or [])
                    if isinstance(nav, list):
                        return {str(x) for x in nav if isinstance(x, str)}
    except Exception:
        pass
    return set()


def _parse_ext_semver_tuple(raw_ver: str) -> Tuple[Tuple[int, ...], str]:
    base = str(raw_ver or "").split("_", 1)[0]
    nums = tuple(int(x) for x in re.findall(r"\d+", base)[:6])
    return (nums, str(raw_ver or ""))


def _chromium_ext_version_sort_key(ver_dir: Union[Path, str]) -> Tuple[Tuple[int, ...], str]:
    return _parse_ext_semver_tuple(ver_dir.name if isinstance(ver_dir, Path) else str(ver_dir))


def discover_chromium_profile_extensions(profile_dir: Path, profile_label: str) -> List[Dict[str, Any]]:
    pref_settings: Dict[str, Any] = {}
    pinned_ids: Set[str] = set()
    for pfn in ("Secure Preferences", "Preferences"):
        fp = profile_dir / pfn
        if fp.is_file():
            try:
                d = json.loads(fp.read_text(encoding="utf-8", errors="replace"))
                ext_root_obj = d.get("extensions") or {}
                es = ext_root_obj.get("settings") or {}
                if isinstance(es, dict):
                    for k, v in es.items():
                        if isinstance(v, dict) and k not in pref_settings:
                            pref_settings[k] = v
                pe = ext_root_obj.get("pinned_extensions")
                if isinstance(pe, list):
                    for pid_x in pe:
                        if isinstance(pid_x, str) and pid_x.strip():
                            pinned_ids.add(pid_x.strip().lower())
            except Exception:
                pass

    candidates: Dict[str, Tuple[Path, Dict[str, Any], bool]] = {}
    ext_root = profile_dir / "Extensions"
    if ext_root.is_dir():
        try:
            for ed in sorted(ext_root.iterdir()):
                if not ed.is_dir() or ed.name == "Temp" or ed.name.startswith("."):
                    continue
                eid = ed.name.lower()
                if eid in _CHROMIUM_INTERNAL_COMPONENT_IDS:
                    continue
                vers = sorted(
                    [v for v in ed.iterdir() if v.is_dir() and (v / "manifest.json").is_file()],
                    key=_chromium_ext_version_sort_key,
                )
                if not vers:
                    continue
                pinfo = pref_settings.get(eid) or {}
                loc = int(pinfo.get("location") or 1)
                if loc in (5, 10) and eid not in _CRX_TO_KNOWN_EXT:
                    continue
                candidates[eid] = (vers[-1], pinfo, loc == 4)
        except OSError:
            pass

    for eid_raw, pinfo in sorted(pref_settings.items()):
        eid = eid_raw.lower()
        if eid in candidates or eid in _CHROMIUM_INTERNAL_COMPONENT_IDS:
            continue
        loc = int(pinfo.get("location") or 0)
        raw_p = str(pinfo.get("path") or "").strip()
        if not raw_p:
            continue
        if loc == 4:
            up_dir = Path(raw_p)
            if not up_dir.is_absolute():
                up_dir = profile_dir / "Extensions" / raw_p
            if (up_dir / "manifest.json").is_file():
                candidates[eid] = (up_dir, pinfo, True)
        elif loc in (5, 10) and eid in _CRX_TO_KNOWN_EXT and (profile_dir / "Local Extension Settings" / eid).is_dir():
            comp_dir = Path(raw_p)
            if (comp_dir / "manifest.json").is_file():
                candidates[eid] = (comp_dir, pinfo, False)

    results: List[Dict[str, Any]] = []
    for eid, (ver_dir, pinfo, is_unpacked) in sorted(candidates.items()):
        try:
            mf = json.loads((ver_dir / "manifest.json").read_text(encoding="utf-8", errors="replace"))
            if not isinstance(mf, dict):
                continue
        except Exception:
            continue
        if mf.get("theme") and not mf.get("background") and not mf.get("content_scripts") and not mf.get("permissions"):
            continue
        name = _resolve_chromium_i18n_string(ver_dir, mf, mf.get("name") or eid)
        desc = _resolve_chromium_i18n_string(ver_dir, mf, mf.get("description") or "")
        ver = str(mf.get("version") or ver_dir.name.split("_")[0])
        hp = str(mf.get("homepage_url") or "")
        bss = mf.get("browser_specific_settings") or mf.get("applications") or {}
        manifest_gecko_id = str(((bss.get("gecko") or {}).get("id")) or "").strip() or None
        state_val = pinfo.get("state")
        dis_reasons = pinfo.get("disable_reasons")
        enabled = (state_val != 0) and not bool(dis_reasons)
        allow_incognito = bool(pinfo.get("incognito") is True)
        pinned = eid in pinned_ids

        granted_origins_set: Set[str] = set(_extract_manifest_origin_patterns(mf))
        for perm_k in ("granted_permissions", "active_permissions", "runtime_granted_permissions"):
            pset = pinfo.get(perm_k)
            if isinstance(pset, dict):
                for h_k in ("explicit_host", "scriptable_host"):
                    h_list = pset.get(h_k)
                    if isinstance(h_list, list):
                        for h_pat in h_list:
                            if isinstance(h_pat, str) and _VALID_WEBEXT_ORIGIN_RE.match(h_pat.strip()):
                                granted_origins_set.add(h_pat.strip())

        les_cnt, les_samples = _summarize_chromium_leveldb_json_dir(profile_dir / "Local Extension Settings" / eid)
        ses_cnt, ses_samples = _summarize_chromium_leveldb_json_dir(profile_dir / "Sync Extension Settings" / eid)
        idb_labels, idb_cnt = _summarize_chromium_ext_idb(profile_dir, eid)
        samples = (les_samples + [f"sync:{k}" for k in ses_samples])[:12]

        results.append({
            "source_engine": "chromium",
            "source_id": eid,
            "name": name,
            "version": ver,
            "description": desc,
            "homepage_url": hp,
            "manifest_gecko_id": manifest_gecko_id,
            "enabled": enabled,
            "allow_incognito": allow_incognito,
            "pinned": pinned,
            "granted_origins": sorted(granted_origins_set),
            "is_unpacked": is_unpacked,
            "ext_dir": ver_dir,
            "profile_dir": profile_dir,
            "profile_label": profile_label,
            "storage_local_count": les_cnt,
            "storage_sync_count": ses_cnt,
            "ext_ls_count": 0,
            "idb_databases": idb_labels,
            "idb_item_count": idb_cnt,
            "sample_keys": samples,
        })
    return results


def _parse_gecko_uuids_from_prefs(profile_dir: Path) -> Dict[str, str]:
    prefs_p = profile_dir / "prefs.js"
    if not prefs_p.is_file():
        return {}
    try:
        for line in prefs_p.read_text(encoding="utf-8", errors="replace").splitlines():
            if 'user_pref("extensions.webextensions.uuids",' in line:
                s = line.find('", "')
                e = line.rfind('");')
                if s != -1 and e != -1 and e > s + 3:
                    inner = json.loads(line[s + 3 : e + 1])
                    parsed = json.loads(inner)
                    if isinstance(parsed, dict):
                        return {str(k): str(v) for k, v in parsed.items() if k and v}
    except Exception:
        pass
    return {}


def _read_gecko_sync_map(profile_dir: Path) -> Dict[str, Dict[str, Any]]:
    sync_sq = profile_dir / "storage-sync-v2.sqlite"
    if not sync_sq.is_file():
        return {}
    out: Dict[str, Dict[str, Any]] = {}
    try:
        with SQLiteSnapshot(sync_sq, prefix="c2f-extsync-") as snap:
            conn = SQLiteSnapshot.connect_readonly(snap)
            try:
                rows = conn.execute("SELECT ext_id, data FROM storage_sync_data WHERE data IS NOT NULL").fetchall()
            finally:
                conn.close()
        for ext_id, raw_json in rows:
            if not ext_id or not raw_json:
                continue
            try:
                d = json.loads(str(raw_json))
                if isinstance(d, dict):
                    out[str(ext_id)] = d
            except Exception:
                continue
    except Exception:
        pass
    return out


def discover_gecko_profile_extensions(profile_dir: Path, profile_label: str) -> List[Dict[str, Any]]:
    ext_json_p = profile_dir / "extensions.json"
    uuids_map = _parse_gecko_uuids_from_prefs(profile_dir)
    sync_map = _read_gecko_sync_map(profile_dir)
    ext_prefs_map = _read_gecko_extension_preferences(profile_dir)
    pinned_widgets = _read_gecko_pinned_widget_ids(profile_dir)
    addons_raw: List[Dict[str, Any]] = []
    if ext_json_p.is_file():
        try:
            data = json.loads(ext_json_p.read_text(encoding="utf-8", errors="replace"))
            if isinstance(data, dict) and isinstance(data.get("addons"), list):
                addons_raw = list(data["addons"])
        except Exception:
            addons_raw = []

    known_json_ids = {str(a.get("id") or "").strip().lower() for a in addons_raw if isinstance(a, dict)}
    ext_xpis_dir = profile_dir / "extensions"
    if ext_xpis_dir.is_dir():
        for xp in sorted(ext_xpis_dir.glob("*.xpi"), key=lambda p: p.name):
            aid_cand = xp.stem
            if not aid_cand or aid_cand.lower() in known_json_ids:
                continue
            mf_name, mf_ver, mf_desc, mf_hp = aid_cand, "1.0", "", ""
            try:
                with zipfile.ZipFile(xp, "r") as zf:
                    if "manifest.json" in zf.namelist():
                        mf = json.loads(zf.read("manifest.json").decode("utf-8", errors="replace"))
                        raw_nm = str(mf.get("name") or "").strip()
                        if raw_nm and not raw_nm.startswith("__MSG_"):
                            mf_name = raw_nm
                        elif aid_cand.lower() in _GECKO_TO_KNOWN_EXT:
                            mf_name = _GECKO_TO_KNOWN_EXT[aid_cand.lower()][0]
                        mf_ver = str(mf.get("version") or "1.0")
                        mf_desc = str(mf.get("description") or "")
                        mf_hp = str(mf.get("homepage_url") or "")
            except Exception:
                if aid_cand.lower() in _GECKO_TO_KNOWN_EXT:
                    mf_name = _GECKO_TO_KNOWN_EXT[aid_cand.lower()][0]
            addons_raw.append({
                "id": aid_cand,
                "location": "app-profile",
                "type": "extension",
                "version": mf_ver,
                "active": True,
                "userDisabled": False,
                "appDisabled": False,
                "path": str(xp),
                "defaultLocale": {"name": mf_name, "description": mf_desc, "homepageURL": mf_hp},
            })
            known_json_ids.add(aid_cand.lower())

    seen_ids: Set[str] = set()
    results: List[Dict[str, Any]] = []
    for a in addons_raw:
        if not isinstance(a, dict):
            continue
        loc = str(a.get("location") or "")
        if loc in ("app-system-defaults", "app-builtin", "app-system-addons", "app-builtin-addons"):
            continue
        if str(a.get("type") or "extension") not in ("extension", "webextension"):
            continue
        aid = str(a.get("id") or "").strip()
        if not aid or any(aid.lower().endswith(sfx) for sfx in _GECKO_BUILTIN_SUFFIXES):
            continue
        seen_ids.add(aid)
        def_loc = a.get("defaultLocale") or {}
        name = str(def_loc.get("name") or aid).strip()
        desc = str(def_loc.get("description") or "").strip()
        hp = str(def_loc.get("homepageURL") or "").strip()
        ver = str(a.get("version") or "0.0")
        enabled = bool(a.get("active")) and not bool(a.get("userDisabled")) and not bool(a.get("appDisabled"))
        xpi_p = profile_dir / "extensions" / f"{aid}.xpi"
        if not xpi_p.is_file() and a.get("path"):
            cand_p = Path(str(a["path"]))
            if cand_p.is_file():
                xpi_p = cand_p

        uid = uuids_map.get(aid)
        loc_cnt = 0
        samples: List[str] = []
        idb_labels: List[str] = []
        idb_cnt = 0
        if uid:
            sl_sq = profile_dir / "storage" / "default" / f"moz-extension+++{uid}^userContextId=4294967295" / "idb" / "3647222921wleabcEoxlt-eengsairo.sqlite"
            if sl_sq.is_file():
                try:
                    with SQLiteSnapshot(sl_sq, prefix="c2f-gext-") as snap:
                        conn = SQLiteSnapshot.connect_readonly(snap)
                        try:
                            loc_cnt = int(conn.execute("SELECT COUNT(*) FROM object_data").fetchone()[0])
                            krows = conn.execute("SELECT key FROM object_data LIMIT 10").fetchall()
                            samples.extend(str(decode_gecko_idb_key(bytes(r[0]))) for r in krows)
                        finally:
                            conn.close()
                except Exception:
                    pass
            def_idb_dir = profile_dir / "storage" / "default" / f"moz-extension+++{uid}" / "idb"
            if def_idb_dir.is_dir():
                for sq in sorted(def_idb_dir.glob("*.sqlite")):
                    try:
                        with SQLiteSnapshot(sq, prefix="c2f-gidb-") as snap:
                            conn = SQLiteSnapshot.connect_readonly(snap)
                            try:
                                dbn_row = conn.execute("SELECT name FROM database LIMIT 1").fetchone()
                                cnt_row = conn.execute("SELECT COUNT(*) FROM object_data").fetchone()
                                dbn = str(dbn_row[0]) if dbn_row else sq.stem
                                rc = int(cnt_row[0]) if cnt_row else 0
                                if rc > 0:
                                    idb_labels.append(f"{dbn} ({rc})")
                                    idb_cnt += rc
                            finally:
                                conn.close()
                    except Exception:
                        continue
        if loc_cnt == 0:
            leg_js = profile_dir / "browser-extension-data" / aid / "storage.js"
            if leg_js.is_file():
                try:
                    jd = json.loads(leg_js.read_text(encoding="utf-8", errors="replace"))
                    if isinstance(jd, dict):
                        loc_cnt = len(jd)
                        samples.extend(list(jd.keys())[:10])
                except Exception:
                    pass
        s_dict = sync_map.get(aid) or {}
        sync_cnt = len(s_dict)
        if s_dict:
            samples.extend(f"sync:{k}" for k in list(s_dict.keys())[:6])

        ep_entry = ext_prefs_map.get(aid) or {}
        ep_perms = ep_entry.get("permissions") if isinstance(ep_entry.get("permissions"), list) else []
        ep_origins = [
            str(o).strip()
            for o in (ep_entry.get("origins") or [])
            if isinstance(o, str) and _VALID_WEBEXT_ORIGIN_RE.match(str(o).strip())
        ]
        user_perms_origins = [
            str(o).strip()
            for o in ((a.get("userPermissions") or {}).get("origins") or [])
            if isinstance(o, str) and _VALID_WEBEXT_ORIGIN_RE.match(str(o).strip())
        ]
        allow_incognito = "internal:privateBrowsingAllowed" in ep_perms
        pinned = f"{_gecko_make_widget_id(aid)}-browser-action" in pinned_widgets

        results.append({
            "source_engine": "gecko",
            "source_id": aid,
            "gecko_uuid": uid,
            "name": name,
            "version": ver,
            "description": desc,
            "homepage_url": hp,
            "enabled": enabled,
            "allow_incognito": allow_incognito,
            "pinned": pinned,
            "granted_origins": sorted(set(ep_origins) | set(user_perms_origins)),
            "is_unpacked": xpi_p.is_dir(),
            "xpi_path": xpi_p if xpi_p.is_file() else None,
            "profile_dir": profile_dir,
            "profile_label": profile_label,
            "storage_local_count": loc_cnt,
            "storage_sync_count": sync_cnt,
            "ext_ls_count": 0,
            "idb_databases": idb_labels,
            "idb_item_count": idb_cnt,
            "sample_keys": samples[:12],
        })
    return results


def _get_local_peer_extension_index() -> Dict[str, Any]:
    """Scan local Chromium & Gecko profiles once (cached 45s) for cross-browser name/homepage ID matching & local signed .xpi reuse."""
    global _LOCAL_PEER_EXT_INDEX_CACHE
    now_m = time.monotonic()
    with _CACHE_LOCK:
        if _LOCAL_PEER_EXT_INDEX_CACHE[1] and (now_m - _LOCAL_PEER_EXT_INDEX_CACHE[0]) < 45.0:
            return _LOCAL_PEER_EXT_INDEX_CACHE[1]

    gecko_by_id: Dict[str, Dict[str, Any]] = {}
    gecko_by_name: Dict[str, Dict[str, Any]] = {}
    gecko_by_hp: Dict[str, Dict[str, Any]] = {}
    crx_by_id: Dict[str, Dict[str, Any]] = {}
    crx_by_name: Dict[str, Dict[str, Any]] = {}
    crx_by_hp: Dict[str, Dict[str, Any]] = {}

    for _, _, g_profs in discover_installed_gecko_browsers():
        try:
            for zp in g_profs:
                ext_j = zp.path / "extensions.json"
                if not ext_j.is_file():
                    continue
                data = json.loads(ext_j.read_text(encoding="utf-8", errors="replace"))
                for a in (data.get("addons") or []):
                    if not isinstance(a, dict) or a.get("location") in ("app-system-defaults", "app-builtin", "app-system-addons", "app-builtin-addons"):
                        continue
                    aid = str(a.get("id") or "").strip()
                    if not aid or any(aid.lower().endswith(s) for s in _GECKO_BUILTIN_SUFFIXES):
                        continue
                    dl = a.get("defaultLocale") or {}
                    nm = str(dl.get("name") or "").strip()
                    hp = _normalize_ext_homepage(str(dl.get("homepageURL") or ""))
                    xpi = zp.path / "extensions" / f"{aid}.xpi"
                    rec = {"gecko_id": aid, "name": nm, "xpi_path": xpi if xpi.is_file() else None}
                    if aid.lower() not in gecko_by_id or (rec["xpi_path"] and not gecko_by_id[aid.lower()].get("xpi_path")):
                        gecko_by_id[aid.lower()] = rec
                    nn = _normalize_ext_match_name(nm)
                    if nn and nn not in gecko_by_name:
                        gecko_by_name[nn] = rec
                    if hp and hp not in gecko_by_hp:
                        gecko_by_hp[hp] = rec
        except Exception:
            continue

    for _, c_root in discover_installed_chromium_browsers():
        try:
            for cp in discover_arc_profiles(c_root, include_storage_counts=False):
                ext_d = cp.profile_dir / "Extensions"
                if not ext_d.is_dir():
                    continue
                for ed in ext_d.iterdir():
                    if not ed.is_dir() or ed.name == "Temp" or ed.name.lower() in _CHROMIUM_INTERNAL_COMPONENT_IDS:
                        continue
                    vers = sorted(
                        [v for v in ed.iterdir() if v.is_dir() and (v / "manifest.json").is_file()],
                        key=_chromium_ext_version_sort_key,
                    )
                    if not vers:
                        continue
                    mf = json.loads((vers[-1] / "manifest.json").read_text(encoding="utf-8", errors="replace"))
                    nm = _resolve_chromium_i18n_string(vers[-1], mf, mf.get("name") or "")
                    hp = _normalize_ext_homepage(str(mf.get("homepage_url") or ""))
                    rec_c = {"crx_id": ed.name.lower(), "name": nm}
                    crx_by_id[ed.name.lower()] = rec_c
                    nn = _normalize_ext_match_name(nm)
                    if nn and nn not in crx_by_name:
                        crx_by_name[nn] = rec_c
                    if hp and hp not in crx_by_hp:
                        crx_by_hp[hp] = rec_c
        except Exception:
            continue

    idx = {
        "gecko_by_id": gecko_by_id,
        "gecko_by_name": gecko_by_name,
        "gecko_by_hp": gecko_by_hp,
        "crx_by_id": crx_by_id,
        "crx_by_name": crx_by_name,
        "crx_by_hp": crx_by_hp,
    }
    with _CACHE_LOCK:
        _LOCAL_PEER_EXT_INDEX_CACHE = (time.monotonic(), idx)
    return idx


def _match_extension_to_target(
    ext_item: Dict[str, Any],
    target_engine: str,
    peer_idx: Dict[str, Any],
) -> Tuple[Optional[str], Optional[str], str, Optional[Path]]:
    """Return `(target_id, amo_slug, match_source, local_cached_xpi_path)`."""
    src_eng = str(ext_item.get("source_engine") or "")
    src_id = str(ext_item.get("source_id") or "")
    name = str(ext_item.get("name") or "")
    norm_nm = _normalize_ext_match_name(name)
    norm_hp = _normalize_ext_homepage(str(ext_item.get("homepage_url") or ""))

    if target_engine == "gecko":
        if src_eng == "gecko":
            cached_xpi = ext_item.get("xpi_path") or (peer_idx["gecko_by_id"].get(src_id.lower()) or {}).get("xpi_path")
            k_ent = _GECKO_TO_KNOWN_EXT.get(src_id.lower())
            return src_id, (k_ent[3] if k_ent else None), "same_engine", cached_xpi
        if ext_item.get("target_gecko_id"):
            gid = str(ext_item["target_gecko_id"])
            cxpi = (peer_idx["gecko_by_id"].get(gid.lower()) or {}).get("xpi_path")
            return gid, ext_item.get("amo_slug"), "bundle_meta", cxpi
        mf_gid = ext_item.get("manifest_gecko_id")
        if mf_gid:
            cxpi = (peer_idx["gecko_by_id"].get(str(mf_gid).lower()) or {}).get("xpi_path")
            k_ent = _GECKO_TO_KNOWN_EXT.get(str(mf_gid).lower())
            return str(mf_gid), (k_ent[3] if k_ent else None), "manifest", cxpi
        k_ent = _CRX_TO_KNOWN_EXT.get(src_id.lower()) or (
            _NORM_NAME_TO_KNOWN_EXT.get(norm_nm) if norm_nm else None
        )
        if k_ent:
            gid = k_ent[2]
            slug = k_ent[3]
            if not gid and norm_nm and norm_nm in peer_idx["gecko_by_name"]:
                gid = peer_idx["gecko_by_name"][norm_nm]["gecko_id"]
            cxpi = (peer_idx["gecko_by_id"].get(gid.lower()) or {}).get("xpi_path") if gid else None
            return gid, slug, "registry", cxpi
        peer_hit = (peer_idx["gecko_by_hp"].get(norm_hp) if norm_hp else None) or (
            peer_idx["gecko_by_name"].get(norm_nm) if norm_nm else None
        )
        if peer_hit:
            gid = peer_hit["gecko_id"]
            return gid, None, "local_peer", peer_hit.get("xpi_path")
        return None, None, "amo_auto", None

    # target_engine == "chromium"
    if src_eng == "chromium":
        return src_id.lower(), None, "same_engine", None
    if ext_item.get("target_crx_id"):
        return str(ext_item["target_crx_id"]).lower(), None, "bundle_meta", None
    k_ent = _GECKO_TO_KNOWN_EXT.get(src_id.lower()) or (
        _NORM_NAME_TO_KNOWN_EXT.get(norm_nm) if norm_nm else None
    )
    if k_ent and k_ent[1]:
        return k_ent[1][0].lower(), k_ent[3], "registry", None
    peer_c = (peer_idx["crx_by_hp"].get(norm_hp) if norm_hp else None) or (
        peer_idx["crx_by_name"].get(norm_nm) if norm_nm else None
    )
    if peer_c:
        return str(peer_c["crx_id"]).lower(), None, "local_peer", None
    return None, None, "unmatched", None


def _merge_ext_profile_item(
    prev: Dict[str, Any],
    item: Dict[str, Any],
    prof_name: Optional[str] = None,
) -> Dict[str, Any]:
    combined_profs = list(prev.get("source_profiles") or [])
    extra_profs = [prof_name] if prof_name else [str(x) for x in (item.get("source_profiles") or []) if str(x)]
    for ep_name in extra_profs:
        if ep_name not in combined_profs:
            combined_profs.append(ep_name)
    comb_en = bool(prev.get("enabled", False) or item.get("enabled", False))
    comb_inc = bool(prev.get("allow_incognito", False) or item.get("allow_incognito", False))
    comb_pin = bool(prev.get("pinned", False) or item.get("pinned", False))
    comb_orig = sorted(set(prev.get("granted_origins") or ()) | set(item.get("granted_origins") or ()))
    item_score = (
        int(item.get("storage_local_count") or 0)
        + int(item.get("storage_sync_count") or 0)
        + int(item.get("ext_ls_count") or 0)
        + int(item.get("idb_item_count") or 0),
        1 if item.get("is_unpacked") else 0,
        _parse_ext_semver_tuple(str(item.get("version") or "")),
    )
    prev_score = (
        int(prev.get("storage_local_count") or 0)
        + int(prev.get("storage_sync_count") or 0)
        + int(prev.get("ext_ls_count") or 0)
        + int(prev.get("idb_item_count") or 0),
        1 if prev.get("is_unpacked") else 0,
        _parse_ext_semver_tuple(str(prev.get("version") or "")),
    )
    if item_score > prev_score:
        winner, loser = dict(item), prev
    else:
        winner, loser = dict(prev), item
    extra_srcs: List[Dict[str, Any]] = list(winner.get("extra_sources") or [])
    loser_desc = {
        "source_engine": loser.get("source_engine"),
        "source_id": loser.get("source_id"),
        "profile_dir": loser.get("profile_dir"),
        "gecko_uuid": loser.get("gecko_uuid"),
        "bundle_payload": loser.get("bundle_payload"),
    }
    if any(loser_desc.get(k) for k in ("profile_dir", "bundle_payload")) and loser_desc not in extra_srcs:
        extra_srcs.append(loser_desc)
    for l_ex in (loser.get("extra_sources") or []):
        if isinstance(l_ex, dict) and l_ex not in extra_srcs:
            extra_srcs.append(l_ex)
    if extra_srcs:
        winner["extra_sources"] = extra_srcs
    winner["source_profiles"] = combined_profs
    winner["enabled"] = comb_en
    winner["allow_incognito"] = comb_inc
    winner["pinned"] = comb_pin
    winner["granted_origins"] = comb_orig
    return winner


def _collect_source_extensions_raw(
    src_ep: Optional[ResolvedEndpoint],
    *,
    source_profile_filters: Sequence[str] = (),
    bundle_data: Optional[Dict[str, Any]] = None,
) -> List[Dict[str, Any]]:
    low_pf = {str(x).strip().lower() for x in source_profile_filters if str(x).strip()}
    merged: Dict[str, Dict[str, Any]] = {}

    if bundle_data is not None:
        for b_ext in (bundle_data.get("extensions") or []):
            if not isinstance(b_ext, dict):
                continue
            e_profs = [str(x) for x in (b_ext.get("source_profiles") or ["Default"])]
            if low_pf and not any(p.lower() in low_pf for p in e_profs):
                continue
            sid = str(b_ext.get("source_id") or b_ext.get("ext_key") or "").strip()
            if not sid:
                continue
            s_loc = b_ext.get("storage_local") or {}
            s_syn = b_ext.get("storage_sync") or {}
            s_els = b_ext.get("ext_local_storage") or {}
            s_sty = b_ext.get("stylus_styles") or []
            samples = (list(s_loc.keys())[:8] + [f"sync:{k}" for k in list(s_syn.keys())[:4]])[:12]
            idb_lbls = [f"stylish ({len(s_sty)})"] if s_sty else []
            merged[sid] = {
                "source_engine": str(b_ext.get("source_engine") or "bundle"),
                "source_id": sid,
                "target_crx_id": b_ext.get("crx_id"),
                "target_gecko_id": b_ext.get("gecko_id"),
                "amo_slug": b_ext.get("amo_slug"),
                "name": str(b_ext.get("name") or sid),
                "version": str(b_ext.get("version") or "1.0"),
                "description": str(b_ext.get("description") or ""),
                "homepage_url": str(b_ext.get("homepage_url") or ""),
                "enabled": bool(b_ext.get("enabled", True)),
                "allow_incognito": bool(b_ext.get("allow_incognito", False)),
                "pinned": bool(b_ext.get("pinned", False)),
                "granted_origins": [str(x) for x in (b_ext.get("granted_origins") or []) if isinstance(x, str)],
                "is_unpacked": False,
                "source_profiles": e_profs,
                "storage_local_count": len(s_loc),
                "storage_sync_count": len(s_syn),
                "ext_ls_count": len(s_els),
                "idb_databases": idb_lbls,
                "idb_item_count": len(s_sty),
                "sample_keys": samples,
                "bundle_payload": b_ext,
            }
        return list(merged.values())

    if src_ep is None:
        return []

    if src_ep.engine == "chromium":
        c_profs = src_ep.chromium_profiles
        if low_pf:
            c_profs = [p for p in c_profs if p.dir_name.lower() in low_pf or p.display_name.lower() in low_pf]
        for cp in c_profs:
            for item in discover_chromium_profile_extensions(cp.profile_dir, cp.display_name):
                sid = item["source_id"]
                prev = merged.get(sid)
                if prev is None:
                    item["source_profiles"] = [cp.display_name]
                    merged[sid] = item
                else:
                    merged[sid] = _merge_ext_profile_item(prev, item, cp.display_name)
    else:
        g_profs = src_ep.gecko_profiles
        if low_pf:
            g_profs = [p for p in g_profs if p.name.lower() in low_pf or p.path.name.lower() in low_pf or str(p.path).lower() in low_pf]
        for gp in g_profs:
            for item in discover_gecko_profile_extensions(gp.path, gp.name):
                sid = item["source_id"]
                prev = merged.get(sid)
                if prev is None:
                    item["source_profiles"] = [gp.name]
                    merged[sid] = item
                else:
                    merged[sid] = _merge_ext_profile_item(prev, item, gp.name)

    return list(merged.values())


def scan_any_extension_catalog(
    src_ep: Optional[ResolvedEndpoint],
    *,
    source_profile_filters: Sequence[str] = (),
    target_ep: Optional[ResolvedEndpoint] = None,
    target_profile_selector: Optional[str] = None,
    bundle_data: Optional[Dict[str, Any]] = None,
) -> List[ExtensionCatalogEntry]:
    raw_items = _collect_source_extensions_raw(
        src_ep,
        source_profile_filters=source_profile_filters,
        bundle_data=bundle_data,
    )
    peer_idx = _get_local_peer_extension_index()
    tgt_engine = target_ep.engine if target_ep is not None else ("gecko" if (src_ep and src_ep.engine == "chromium") else "chromium")

    target_installed_map: Dict[str, bool] = {}
    gecko_allows_unsigned = False
    if target_ep is not None:
        if target_ep.engine == "gecko" and target_ep.gecko_profiles:
            tzp = select_zen_profile(target_ep.gecko_profiles, target_profile_selector)
            for te in discover_gecko_profile_extensions(tzp.path, tzp.name):
                target_installed_map[str(te["source_id"]).lower()] = bool(te["enabled"])
            prefs_p = tzp.path / "prefs.js"
            if prefs_p.is_file():
                try:
                    gecko_allows_unsigned = 'user_pref("xpinstall.signatures.required", false)' in prefs_p.read_text(encoding="utf-8", errors="replace")
                except Exception:
                    pass
        elif target_ep.engine == "chromium" and target_ep.chromium_profiles:
            tcp = select_chromium_profile(target_ep.chromium_profiles, target_profile_selector)
            for te in discover_chromium_profile_extensions(tcp.profile_dir, tcp.display_name):
                target_installed_map[str(te["source_id"]).lower()] = bool(te["enabled"])

    entries: List[ExtensionCatalogEntry] = []
    for item in raw_items:
        tgt_id, amo_slug, match_src, local_xpi = _match_extension_to_target(item, tgt_engine, peer_idx)
        t_inst = bool(tgt_id and tgt_id.lower() in target_installed_map)
        t_en = bool(tgt_id and target_installed_map.get(tgt_id.lower(), False))
        src_en = bool(item.get("enabled", True))
        has_cfg = (item["storage_local_count"] + item["storage_sync_count"] + item["idb_item_count"] + item["ext_ls_count"]) > 0
        dis_sfx = "" if src_en else "(保持禁用)"

        if tgt_engine == "gecko":
            if t_inst:
                inst_mode = "already_installed"
                if src_en:
                    inst_label = "目标已安装 · 同步配置" if t_en else "目标已安装(禁用) · 启用并同步配置"
                else:
                    inst_label = "目标已安装(启用) · 设为禁用并同步配置" if t_en else "目标已安装(禁用) · 保持禁用并同步配置"
                can_mig = True
            elif local_xpi is not None and local_xpi.is_file():
                inst_mode = "local_xpi"
                inst_label = f"本地签名 .xpi 零联网直装{dis_sfx} + 配置"
                can_mig = True
            elif tgt_id or amo_slug:
                inst_mode = "amo_download"
                inst_label = f"AMO 官方签名 .xpi 直装{dis_sfx} + 配置"
                can_mig = True
            elif item.get("is_unpacked") and gecko_allows_unsigned:
                inst_mode = "unpacked_repack"
                inst_label = f"未打包拓展转码 MV3 .xpi 直装{dis_sfx} + 配置"
                can_mig = True
            elif gecko_allows_unsigned and _can_repack_chromium_ext_for_gecko(item.get("ext_dir"), is_unpacked=bool(item.get("is_unpacked"))):
                inst_mode = "amo_auto"
                inst_label = f"导入时 AMO 检索（无则 MV3 转码直装{dis_sfx}）"
                can_mig = True
            else:
                inst_mode = "amo_auto"
                inst_label = f"导入时 AMO 自动检索直装{dis_sfx} + 配置"
                can_mig = True
        else:
            if t_inst:
                inst_mode = "already_installed"
                if src_en:
                    inst_label = "目标已安装 · 直接同步配置" if t_en else "目标已安装(禁用) · 同步配置"
                else:
                    inst_label = "目标已安装 · 同步禁用态与配置" if t_en else "目标已安装(禁用) · 保持禁用并同步配置"
                can_mig = True
            elif item.get("is_unpacked") and item.get("ext_dir") and tgt_id:
                inst_mode = "unpacked_copy"
                inst_label = f"复制未打包目录{dis_sfx} + 预写入配置"
                can_mig = True
            elif tgt_id:
                inst_mode = "external_json"
                inst_label = "预写入配置 + External Extensions 挂载" if src_en else "仅预写入配置(保持未激活 · 按需安装)"
                can_mig = True
            else:
                inst_mode = "unmatched"
                inst_label = "未匹配到 Chromium 商店 ID"
                can_mig = False

        entries.append(
            ExtensionCatalogEntry(
                ext_key=str(item["source_id"]),
                name=str(item["name"]),
                version=str(item["version"]),
                source_engine=str(item["source_engine"]),
                source_id=str(item["source_id"]),
                source_profiles=list(item.get("source_profiles") or []),
                enabled=src_en,
                is_unpacked=bool(item.get("is_unpacked", False)),
                homepage_url=str(item.get("homepage_url") or ""),
                description=str(item.get("description") or ""),
                target_engine=tgt_engine,
                target_id=tgt_id,
                amo_slug=amo_slug,
                match_source=match_src,
                install_mode=inst_mode,
                install_label=inst_label,
                target_installed=t_inst,
                target_enabled=t_en,
                storage_local_count=int(item["storage_local_count"]),
                storage_sync_count=int(item["storage_sync_count"]),
                ext_ls_count=int(item["ext_ls_count"]),
                idb_databases=list(item["idb_databases"]),
                idb_item_count=int(item["idb_item_count"]),
                sample_keys=list(item["sample_keys"]),
                has_config=has_cfg,
                can_migrate=can_mig,
                allow_incognito=bool(item.get("allow_incognito", False)),
                pinned=bool(item.get("pinned", False)),
            )
        )

    entries.sort(
        key=lambda e: (
            0 if e.can_migrate else 1,
            0 if e.enabled else 1,
            0 if e.has_config else 1,
            -(e.storage_local_count + e.storage_sync_count + e.idb_item_count),
            e.name.lower(),
        )
    )
    return entries


def _is_rebuildable_ext_cache_key(ext_id_or_name: str, key: str, raw_size: int = 0) -> bool:
    k = str(key or "")
    low_id = ext_id_or_name.lower()
    if "ublock" in low_id or low_id in ("cjpalhdlnbpafiamejdnhcphjbkeiagm", "blockjmkbacgjkknlgpkjjiijinjdanf", "ublock0@raymondhill.net"):
        if k.startswith(("cache/", "selfie/")) or (raw_size > 200_000 and "assets" in k):
            return True
    return False


def _unwrap_chromium_blink_idb_value(
    val_bytes: bytes,
    idx1_key: bytes,
    all_kv: Dict[bytes, bytes],
    blob_root: Path,
    db_id: int,
) -> Optional[Any]:
    if not val_bytes:
        return None
    ext_rec: Optional[bytes] = None
    try:
        d_id, os_id, _, p_hdr = _decode_idb_key_prefix(idx1_key, 0)
        idx3_prefix = _encode_idb_key_prefix_bytes(d_id, os_id, 3)
        ext_rec = all_kv.get(idx3_prefix + idx1_key[p_hdr:])
    except Exception:
        ext_rec = None
    try:
        dec = decode_blink_v8_serialized_value(
            val_bytes,
            database_id=db_id,
            blob_entry_bytes=ext_rec,
            blob_root=blob_root,
            strip_record_version=True,
        )
    except Exception:
        return None
    return None if dec is _V8_UNDEF else dec


def _get_chromium_profile_ext_dom_storage(profile_dir: Path) -> Dict[str, Dict[str, str]]:
    """Read all `_chrome-extension://<crx_id>` DOM Local Storage entries once per profile (cached by mtime/size)."""
    ls_dir = profile_dir / "Local Storage" / "leveldb"
    if not ls_dir.is_dir():
        return {}
    sig_parts: List[Tuple[str, int, int]] = []
    try:
        for f in sorted(ls_dir.iterdir()):
            if f.is_file() and f.suffix in (".ldb", ".sst", ".log", ""):
                st = f.stat()
                sig_parts.append((f.name, int(st.st_mtime_ns), int(st.st_size)))
    except OSError:
        return {}
    cache_k = str(ls_dir)
    sig = tuple(sig_parts)
    with _CACHE_LOCK:
        cached = _EXT_DOM_LS_CACHE.get(cache_k)
        if cached is not None and cached[0] == sig:
            return cached[1]

    by_ext: Dict[str, Dict[str, str]] = {}
    pfx = b"_chrome-extension://"
    for k_b, v_b in _read_all_leveldb_live_entries(ls_dir).items():
        if not k_b.startswith(pfx):
            continue
        nul = k_b.find(b"\x00", len(pfx))
        if nul <= len(pfx):
            continue
        cid = k_b[len(pfx) : nul].decode("ascii", errors="ignore").lower()
        if not cid:
            continue
        ks = decode_chromium_domstorage_string(k_b[nul + 1 :])
        vs = decode_chromium_domstorage_string(v_b)
        if ks is not None and vs is not None:
            by_ext.setdefault(cid, {})[ks] = vs

    with _CACHE_LOCK:
        if len(_EXT_DOM_LS_CACHE) >= 32:
            _EXT_DOM_LS_CACHE.clear()
        _EXT_DOM_LS_CACHE[cache_k] = (sig, by_ext)
    return by_ext


def _path_tree_max_mtime_us(*paths: Path) -> int:
    best = 0
    for pt in paths:
        try:
            if pt.is_file():
                best = max(best, int(pt.stat().st_mtime * 1_000_000))
            elif pt.is_dir():
                best = max(best, int(pt.stat().st_mtime * 1_000_000))
                for ch in pt.iterdir():
                    if ch.is_file() and ch.name != "LOCK":
                        best = max(best, int(ch.stat().st_mtime * 1_000_000))
        except OSError:
            continue
    return best


def read_chromium_extension_config(
    profile_dir: Path,
    crx_id: str,
    *,
    strip_rebuildable_caches: bool = False,
) -> Dict[str, Any]:
    storage_local: Dict[str, Any] = {}
    storage_sync: Dict[str, Any] = {}
    ext_ls: Dict[str, str] = {}
    stylus_styles: List[Dict[str, Any]] = []

    les_dir = profile_dir / "Local Extension Settings" / crx_id
    if les_dir.is_dir():
        for k_b, v_b in _read_all_leveldb_live_entries(les_dir).items():
            ks = k_b.decode("utf-8", errors="replace")
            if strip_rebuildable_caches and _is_rebuildable_ext_cache_key(crx_id, ks, len(v_b)):
                continue
            try:
                storage_local[ks] = json.loads(v_b.decode("utf-8"))
            except Exception:
                continue

    ses_dir = profile_dir / "Sync Extension Settings" / crx_id
    if ses_dir.is_dir():
        for k_b, v_b in _read_all_leveldb_live_entries(ses_dir).items():
            ks = k_b.decode("utf-8", errors="replace")
            try:
                storage_sync[ks] = json.loads(v_b.decode("utf-8"))
            except Exception:
                continue

    # Read chrome-extension://<crx_id> keys from cached per-profile Local Storage/leveldb index
    ext_ls = dict(_get_chromium_profile_ext_dom_storage(profile_dir).get(crx_id.lower()) or {})

    # Extract Stylus `stylish` IndexedDB userstyles if present
    idb_ldb = profile_dir / "IndexedDB" / f"chrome-extension_{crx_id}_0.indexeddb.leveldb"
    idb_blob = profile_dir / "IndexedDB" / f"chrome-extension_{crx_id}_0.indexeddb.blob"
    if idb_ldb.is_dir() and crx_id == "clngdbkpkpeebahjckkjfobafhncgmne":
        try:
            kv = _dump_idb_leveldb_live_records(idb_ldb)
            stylish_db_id: Optional[int] = None
            for k_b, v_b in kv.items():
                dbid, osid, idxid, pos = _decode_idb_key_prefix(k_b, 0)
                if dbid == 0 and osid == 0 and idxid == 0 and pos < len(k_b) and k_b[pos] == 201:
                    _, p2 = _read_idb_utf16be_with_len(k_b, pos + 1)
                    dbn, _ = _read_idb_utf16be_with_len(k_b, p2)
                    if dbn == "stylish":
                        stylish_db_id = int.from_bytes(v_b, "little") if (v_b and len(v_b) <= 8) else 0
            if stylish_db_id:
                for k_b, v_b in sorted(kv.items()):
                    dbid, osid, idxid, _ = _decode_idb_key_prefix(k_b, 0)
                    if dbid == stylish_db_id and osid == 1 and idxid == 1:
                        st_obj = _unwrap_chromium_blink_idb_value(v_b, k_b, kv, idb_blob, stylish_db_id)
                        if isinstance(st_obj, dict) and ("sections" in st_obj or "sourceCode" in st_obj or "name" in st_obj):
                            stylus_styles.append(st_obj)
        except Exception:
            pass

    return {
        "storage_local": storage_local,
        "storage_sync": storage_sync,
        "ext_local_storage": ext_ls,
        "stylus_styles": stylus_styles,
        "config_mtime_us": _path_tree_max_mtime_us(les_dir, ses_dir, idb_ldb),
    }


def read_gecko_extension_config(
    profile_dir: Path,
    addon_id: str,
    uuid_str: Optional[str] = None,
    *,
    strip_rebuildable_caches: bool = False,
) -> Dict[str, Any]:
    uid = uuid_str or _parse_gecko_uuids_from_prefs(profile_dir).get(addon_id)
    storage_local: Dict[str, Any] = {}
    storage_sync: Dict[str, Any] = _read_gecko_sync_map(profile_dir).get(addon_id) or {}
    stylus_styles: List[Dict[str, Any]] = []

    if uid:
        sl_sq = profile_dir / "storage" / "default" / f"moz-extension+++{uid}^userContextId=4294967295" / "idb" / "3647222921wleabcEoxlt-eengsairo.sqlite"
        if sl_sq.is_file():
            fdir = sl_sq.with_suffix(".files")
            try:
                with SQLiteSnapshot(sl_sq, prefix="c2f-gread-") as snap:
                    conn = SQLiteSnapshot.connect_readonly(snap)
                    try:
                        rows = conn.execute("SELECT key, file_ids, data FROM object_data").fetchall()
                    finally:
                        conn.close()
                for k_b, fids, d_b in rows:
                    try:
                        ks = str(decode_gecko_idb_key(bytes(k_b)))
                        if fids:
                            fid = str(fids).lstrip(".").split(",")[0].strip()
                            if not fid:
                                continue
                            fp = fdir / fid
                            if not fp.is_file() or fp.is_symlink() or not fp.resolve().is_relative_to(fdir.resolve()):
                                continue
                            if strip_rebuildable_caches and _is_rebuildable_ext_cache_key(addon_id, ks, fp.stat().st_size):
                                continue
                            raw_sc = decompress_snappy_framed(fp.read_bytes())
                        else:
                            raw_db = bytes(d_b) if d_b is not None else b""
                            if not raw_db:
                                continue
                            if strip_rebuildable_caches and _is_rebuildable_ext_cache_key(addon_id, ks, len(raw_db)):
                                continue
                            raw_sc = raw_db if (len(raw_db) >= 8 and struct.unpack_from("<II", raw_db, 0)[1] == SCTAG_HEADER) else snappy_decompress(raw_db)
                        storage_local[ks] = decode_spidermonkey_structured_clone(raw_sc)
                    except Exception:
                        continue
            except Exception:
                pass

        # Read Stylus `stylish` IndexedDB styles if present
        def_idb = profile_dir / "storage" / "default" / f"moz-extension+++{uid}" / "idb"
        if def_idb.is_dir() and addon_id.lower() == "{7a7a4a92-a2a0-41d1-9fd7-1e92480d612d}":
            for sq in sorted(def_idb.glob("*shtsyil.sqlite")):
                fdir_s = sq.with_suffix(".files")
                try:
                    with SQLiteSnapshot(sq, prefix="c2f-gsty-") as snap:
                        conn = SQLiteSnapshot.connect_readonly(snap)
                        try:
                            s_rows = conn.execute("SELECT key, file_ids, data FROM object_data WHERE object_store_id = 1").fetchall()
                        finally:
                            conn.close()
                    for k_b, fids, d_b in s_rows:
                        try:
                            if fids:
                                s_fid = str(fids).lstrip(".").split(",")[0].strip()
                                if not s_fid:
                                    continue
                                s_fp = fdir_s / s_fid
                                if not s_fp.is_file() or s_fp.is_symlink() or not s_fp.resolve().is_relative_to(fdir_s.resolve()):
                                    continue
                                raw_sc = decompress_snappy_framed(s_fp.read_bytes())
                            else:
                                raw_sdb = bytes(d_b) if d_b is not None else b""
                                if not raw_sdb:
                                    continue
                                raw_sc = (
                                    raw_sdb
                                    if (len(raw_sdb) >= 8 and struct.unpack_from("<II", raw_sdb, 0)[1] == SCTAG_HEADER)
                                    else snappy_decompress(raw_sdb)
                                )
                            st_obj = decode_spidermonkey_structured_clone(raw_sc)
                        except Exception:
                            continue
                        if isinstance(st_obj, dict):
                            if "id" not in st_obj:
                                kid = decode_gecko_idb_key(bytes(k_b))
                                if isinstance(kid, int):
                                    st_obj["id"] = kid
                            stylus_styles.append(st_obj)
                except Exception:
                    continue

    if not storage_local:
        leg_js = profile_dir / "browser-extension-data" / addon_id / "storage.js"
        if leg_js.is_file():
            try:
                jd = json.loads(leg_js.read_text(encoding="utf-8", errors="replace"))
                if isinstance(jd, dict):
                    storage_local = jd
            except Exception:
                pass

    sl_cand = (profile_dir / "storage" / "default" / f"moz-extension+++{uid}^userContextId=4294967295" / "idb" / "3647222921wleabcEoxlt-eengsairo.sqlite") if uid else (profile_dir / "__nonexistent__")
    return {
        "storage_local": storage_local,
        "storage_sync": storage_sync,
        "ext_local_storage": {},
        "stylus_styles": stylus_styles,
        "config_mtime_us": _path_tree_max_mtime_us(sl_cand, Path(str(sl_cand) + "-wal"), profile_dir / "browser-extension-data" / addon_id / "storage.js"),
    }


def _collect_extra_sources_backfill_cfg(
    item: Dict[str, Any],
    *,
    target_origin_pfx: Optional[str] = None,
    strip_rebuildable_caches: bool = True,
) -> Dict[str, Any]:
    out_loc: Dict[str, Any] = {}
    out_syn: Dict[str, Any] = {}
    out_els: Dict[str, str] = {}
    out_sty: List[Dict[str, Any]] = []
    seen_sty_ids: Set[Any] = set()
    max_mt = 0
    for ex in (item.get("extra_sources") or []):
        if not isinstance(ex, dict):
            continue
        ex_eng = str(ex.get("source_engine") or "")
        ex_sid = str(ex.get("source_id") or item.get("source_id") or "")
        ex_pfx: Optional[str] = None
        if isinstance(ex.get("bundle_payload"), dict):
            bp = ex["bundle_payload"]
            ecfg = {
                "storage_local": dict(bp.get("storage_local") or {}),
                "storage_sync": dict(bp.get("storage_sync") or {}),
                "ext_local_storage": dict(bp.get("ext_local_storage") or {}),
                "stylus_styles": list(bp.get("stylus_styles") or []),
                "config_mtime_us": int(bp.get("config_mtime_us") or 0),
            }
            ex_pfx = bp.get("origin_prefix")
        elif ex_eng == "chromium" and ex.get("profile_dir") and ex_sid:
            ecfg = read_chromium_extension_config(Path(ex["profile_dir"]), ex_sid, strip_rebuildable_caches=strip_rebuildable_caches)
            ex_pfx = f"chrome-extension://{ex_sid}/"
        elif ex_eng == "gecko" and ex.get("profile_dir") and ex_sid:
            ecfg = read_gecko_extension_config(Path(ex["profile_dir"]), ex_sid, ex.get("gecko_uuid"), strip_rebuildable_caches=strip_rebuildable_caches)
            ex_pfx = f"moz-extension://{ex['gecko_uuid']}/" if ex.get("gecko_uuid") else None
        else:
            continue
        if target_origin_pfx and ex_pfx and ex_pfx != target_origin_pfx:
            ecfg["storage_local"] = _rewrite_ext_origin_refs(ecfg["storage_local"], ex_pfx, target_origin_pfx)
            ecfg["storage_sync"] = _rewrite_ext_origin_refs(ecfg["storage_sync"], ex_pfx, target_origin_pfx)
            ecfg["stylus_styles"] = _rewrite_ext_origin_refs(ecfg["stylus_styles"], ex_pfx, target_origin_pfx)
        for k, v in (ecfg.get("storage_local") or {}).items():
            out_loc.setdefault(k, v)
        for k, v in (ecfg.get("storage_sync") or {}).items():
            out_syn.setdefault(k, v)
        for k, v in (ecfg.get("ext_local_storage") or {}).items():
            out_els.setdefault(str(k), str(v))
        for st_o in (ecfg.get("stylus_styles") or []):
            if isinstance(st_o, dict):
                sid_v = st_o.get("id")
                if sid_v is None or sid_v not in seen_sty_ids:
                    if sid_v is not None:
                        seen_sty_ids.add(sid_v)
                    out_sty.append(st_o)
        max_mt = max(max_mt, int(ecfg.get("config_mtime_us") or 0))
    return {
        "storage_local": out_loc,
        "storage_sync": out_syn,
        "ext_local_storage": out_els,
        "stylus_styles": out_sty,
        "config_mtime_us": max_mt,
    }


def _merge_extra_sources_into_cfg(
    cfg: Dict[str, Any],
    item: Dict[str, Any],
    *,
    primary_origin_pfx: Optional[str] = None,
    strip_rebuildable_caches: bool = True,
) -> None:
    if not item.get("extra_sources"):
        return
    extra = _collect_extra_sources_backfill_cfg(
        item,
        target_origin_pfx=primary_origin_pfx,
        strip_rebuildable_caches=strip_rebuildable_caches,
    )
    loc = cfg.setdefault("storage_local", {})
    for k, v in extra["storage_local"].items():
        loc.setdefault(k, v)
    syn = cfg.setdefault("storage_sync", {})
    for k, v in extra["storage_sync"].items():
        syn.setdefault(k, v)
    if "ext_local_storage" in cfg:
        els = cfg.setdefault("ext_local_storage", {})
        for k, v in extra["ext_local_storage"].items():
            els.setdefault(k, v)
    sty = cfg.setdefault("stylus_styles", [])
    existing_ids = {s.get("id") for s in sty if isinstance(s, dict) and s.get("id") is not None}
    for s_o in extra["stylus_styles"]:
        sid_v = s_o.get("id")
        if sid_v is None or sid_v not in existing_ids:
            if sid_v is not None:
                existing_ids.add(sid_v)
            sty.append(s_o)
    cfg["config_mtime_us"] = max(int(cfg.get("config_mtime_us") or 0), int(extra["config_mtime_us"] or 0))


def _rewrite_ext_origin_refs(obj: Any, src_origin: Optional[str], dst_origin: Optional[str]) -> Any:
    if not src_origin or not dst_origin or src_origin == dst_origin:
        return obj
    if isinstance(obj, str):
        return obj.replace(src_origin, dst_origin) if src_origin in obj else obj
    if isinstance(obj, list):
        return [_rewrite_ext_origin_refs(x, src_origin, dst_origin) for x in obj]
    if isinstance(obj, dict):
        return {str(k): _rewrite_ext_origin_refs(v, src_origin, dst_origin) for k, v in obj.items()}
    return obj


_CHROMIUM_ONLY_EXT_STORAGE_KEYS: Set[str] = {
    "chromiumVariant",
    "sidePanelIgnoresTabs",
    "sidePaneltabId",
    "sidePanelTabId",
}
_EPHEMERAL_WINDOW_TAB_EXT_STORAGE_KEYS: Set[str] = {
    "popupWindowsInfo",
    "active_yt_window_id",
    "notion_active_window_id",
}


def _sanitize_cross_browser_ext_storage_dict(
    kv: Dict[str, Any],
    *,
    src_is_gecko: bool,
    dst_is_gecko: bool,
    target_browser_id: str = "",
) -> Dict[str, Any]:
    """Strip or flip cached browser-engine & transient window/tab IDs in extension `storage.local` / `storage.sync`
    when migrating across engines (or away from Arc's `chromiumVariant: 'arc'`)."""
    if not isinstance(kv, dict) or not kv:
        return dict(kv or {})
    out = dict(kv)
    cross_engine = bool(src_is_gecko != dst_is_gecko)
    if dst_is_gecko:
        for k in _CHROMIUM_ONLY_EXT_STORAGE_KEYS:
            out.pop(k, None)
        if cross_engine:
            for k in _EPHEMERAL_WINDOW_TAB_EXT_STORAGE_KEYS:
                out.pop(k, None)
            if isinstance(out.get("isFirefox"), bool):
                out["isFirefox"] = True
            if isinstance(out.get("isChrome"), bool):
                out["isChrome"] = False
    else:
        if target_browser_id != "arc" and out.get("chromiumVariant") == "arc":
            out.pop("chromiumVariant", None)
            out.pop("sidePanelIgnoresTabs", None)
        if cross_engine:
            for k in _EPHEMERAL_WINDOW_TAB_EXT_STORAGE_KEYS:
                out.pop(k, None)
            out.pop("sidePaneltabId", None)
            out.pop("sidePanelTabId", None)
            if isinstance(out.get("isFirefox"), bool):
                out["isFirefox"] = False
            if isinstance(out.get("isChrome"), bool):
                out["isChrome"] = True
    return out


def _bridge_stylus_styles_into_storage_local(storage_local: Dict[str, Any], stylus_styles: Sequence[Dict[str, Any]]) -> int:
    if not stylus_styles:
        return 0
    bridged = 0
    for idx, st_obj in enumerate(stylus_styles, 1):
        if not isinstance(st_obj, dict):
            continue
        sid = st_obj.get("id")
        if not isinstance(sid, int) or sid <= 0:
            sid = idx
        s_key = f"style-{sid}"
        if s_key in storage_local:
            continue
        cp = dict(st_obj)
        cp["id"] = sid
        storage_local[s_key] = cp
        bridged += 1
    if bridged > 0:
        storage_local["dbInChromeStorage"] = True
    return bridged


def _fetch_amo_json(url: str, headers: Dict[str, str], *, timeout: float = 8.0, retries: int = 2) -> Tuple[Optional[Dict[str, Any]], bool]:
    """Return `(json_obj_or_None, had_transient_network_error)`."""
    import urllib.error

    last_transient = False
    for attempt in range(max(1, retries)):
        try:
            req = urllib.request.Request(url, headers=headers)
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                return json.loads(resp.read().decode("utf-8")), False
        except urllib.error.HTTPError as he:
            if he.code in (400, 401, 403, 404, 410):
                return None, False
            last_transient = True
        except Exception:
            last_transient = True
        if attempt + 1 < retries:
            time.sleep(0.25)
    return None, last_transient


def _get_amo_chrome_browser_mappings(headers: Dict[str, str]) -> Dict[str, str]:
    """Fetch AMO official `browser-mappings/?browser=chrome` (`crx_id -> gecko_guid`), cached 10 minutes."""
    global _AMO_CHROME_MAPPINGS_CACHE
    now_m = time.monotonic()
    with _CACHE_LOCK:
        if _AMO_CHROME_MAPPINGS_CACHE[1] is not None and (now_m - _AMO_CHROME_MAPPINGS_CACHE[0]) < 600.0:
            return _AMO_CHROME_MAPPINGS_CACHE[1]

    mapping: Dict[str, str] = {}
    next_url: Optional[str] = "https://addons.mozilla.org/api/v5/addons/browser-mappings/?browser=chrome&page_size=100"
    had_err = False
    pages = 0
    while next_url and pages < 25:
        pages += 1
        data, net_err = _fetch_amo_json(next_url, headers, timeout=6.0, retries=2)
        if data is None:
            had_err = net_err
            break
        for row in (data.get("results") or []):
            if isinstance(row, dict) and row.get("extension_id") and row.get("addon_guid"):
                mapping[str(row["extension_id"]).strip().lower()] = str(row["addon_guid"]).strip()
        nxt = data.get("next")
        next_url = str(nxt) if (isinstance(nxt, str) and nxt.startswith("https://addons.mozilla.org/")) else None

    if not had_err:
        with _CACHE_LOCK:
            _AMO_CHROME_MAPPINGS_CACHE = (now_m, mapping)
    return mapping


def _lookup_amo_addon(
    *,
    slug_or_guid: Optional[str] = None,
    search_name: Optional[str] = None,
    homepage_url: str = "",
    crx_id: Optional[str] = None,
) -> Optional[Dict[str, Any]]:
    norm_hp_key = _normalize_ext_homepage(homepage_url)
    cache_k = f"{slug_or_guid or ''}||{search_name or ''}||{crx_id or ''}||{norm_hp_key}"
    with _CACHE_LOCK:
        if cache_k in _AMO_LOOKUP_CACHE:
            return _AMO_LOOKUP_CACHE[cache_k]

    headers = {"User-Agent": f"browser-sessions/{TOOL_VERSION} (Extension-Migrator)", "Accept": "application/json"}
    result: Optional[Dict[str, Any]] = None
    had_transient_err = False

    eff_slug_or_guid = slug_or_guid
    if not eff_slug_or_guid and crx_id:
        eff_slug_or_guid = _get_amo_chrome_browser_mappings(headers).get(crx_id.strip().lower())

    if eff_slug_or_guid:
        enc_k = urllib.parse.quote(eff_slug_or_guid, safe="")
        url = f"https://addons.mozilla.org/api/v5/addons/addon/{enc_k}/"
        data, net_err = _fetch_amo_json(url, headers, timeout=8.0, retries=2)
        had_transient_err = had_transient_err or net_err
        if isinstance(data, dict):
            f_obj = ((data.get("current_version") or {}).get("file") or {})
            if data.get("guid") and f_obj.get("url"):
                result = {
                    "guid": str(data["guid"]),
                    "slug": str(data.get("slug") or ""),
                    "version": str((data.get("current_version") or {}).get("version") or ""),
                    "url": str(f_obj["url"]),
                    "hash": str(f_obj.get("hash") or ""),
                }

    if result is None and search_name:
        q = urllib.parse.quote(search_name.strip())
        s_url = f"https://addons.mozilla.org/api/v5/addons/search/?q={q}&app=firefox&type=extension&page_size=6"
        norm_full_nm = _normalize_ext_full_name(search_name)
        norm_target_nm = _normalize_ext_match_name(search_name)
        norm_target_hp = _normalize_ext_homepage(homepage_url)
        s_data, net_err = _fetch_amo_json(s_url, headers, timeout=8.0, retries=2)
        had_transient_err = had_transient_err or net_err
        if isinstance(s_data, dict):
            parsed_cands: List[Tuple[Dict[str, Any], Dict[str, Any], List[str], List[str]]] = []
            for cand in (s_data.get("results") or []):
                if not isinstance(cand, dict):
                    continue
                f_obj = ((cand.get("current_version") or {}).get("file") or {})
                if not (cand.get("guid") and f_obj.get("url")):
                    continue
                nm_obj = cand.get("name")
                cand_names = list(nm_obj.values()) if isinstance(nm_obj, dict) else [str(nm_obj or "")]
                hp_obj = cand.get("homepage")
                cand_hps: List[str] = []
                if isinstance(hp_obj, dict):
                    for v in hp_obj.values():
                        if isinstance(v, dict):
                            cand_hps.extend(str(x) for x in v.values())
                        elif isinstance(v, str):
                            cand_hps.append(v)
                elif isinstance(hp_obj, str):
                    cand_hps.append(hp_obj)
                parsed_cands.append((cand, f_obj, cand_names, cand_hps))

            matched_pair: Optional[Tuple[Dict[str, Any], Dict[str, Any]]] = None
            for cand, f_obj, cand_names, cand_hps in parsed_cands:
                full_match = bool(norm_full_nm and any(_normalize_ext_full_name(cn) == norm_full_nm for cn in cand_names))
                hp_match = bool(norm_target_hp and any(_normalize_ext_homepage(ch) == norm_target_hp for ch in cand_hps))
                if full_match or hp_match:
                    matched_pair = (cand, f_obj)
                    break
            if matched_pair is None and norm_target_nm:
                for cand, f_obj, cand_names, _ in parsed_cands:
                    if any(_normalize_ext_match_name(cn) == norm_target_nm for cn in cand_names):
                        matched_pair = (cand, f_obj)
                        break
            if matched_pair is not None:
                cand, f_obj = matched_pair
                result = {
                    "guid": str(cand["guid"]),
                    "slug": str(cand.get("slug") or ""),
                    "version": str((cand.get("current_version") or {}).get("version") or ""),
                    "url": str(f_obj["url"]),
                    "hash": str(f_obj.get("hash") or ""),
                }

    if result is not None or not had_transient_err:
        with _CACHE_LOCK:
            _AMO_LOOKUP_CACHE[cache_k] = result
    return result


_AMO_ALLOWED_DOWNLOAD_HOSTS: Tuple[str, ...] = (
    "addons.mozilla.org",
    "addons.cdn.mozilla.net",
    "services.addons.mozilla.org",
)
_AMO_MAX_XPI_BYTES = 100 * 1024 * 1024


def _is_allowed_amo_https_url(url_str: str) -> bool:
    try:
        sp = urllib.parse.urlsplit(str(url_str or "").strip())
    except Exception:
        return False
    return sp.scheme == "https" and (sp.hostname or "").lower() in _AMO_ALLOWED_DOWNLOAD_HOSTS


def _is_valid_chromium_ext_id(cid: Any) -> bool:
    return bool(isinstance(cid, str) and re.fullmatch(r"[a-p]{32}", cid))


def _is_safe_gecko_addon_id(gid: Any) -> bool:
    if not isinstance(gid, str):
        return False
    if not gid or len(gid) > 255 or gid != gid.strip() or gid in (".", ".."):
        return False
    if any(ch in gid for ch in ("/", "\\", "\x00", "\r", "\n", '"', "'", ";")) or ".." in gid:
        return False
    return True


def _download_verified_amo_xpi(amo_meta: Dict[str, Any], dest_xpi: Path) -> bool:
    dl_url = str(amo_meta.get("url") or "").strip()
    exp_hash = str(amo_meta.get("hash") or "").strip().lower()
    if not _is_allowed_amo_https_url(dl_url):
        return False
    if not re.fullmatch(r"sha256:[0-9a-f]{64}", exp_hash):
        return False
    exp_digest = exp_hash.split(":", 1)[1]

    class _AmoSafeRedirectHandler(urllib.request.HTTPRedirectHandler):
        def redirect_request(self, req: Any, fp: Any, code: int, msg: str, headers: Any, newurl: str) -> Any:
            resolved_url = urllib.parse.urljoin(req.full_url, newurl)
            if not _is_allowed_amo_https_url(resolved_url):
                raise urllib.error.URLError(f"AMO 下载重定向到非授信域名: {resolved_url}")
            return super().redirect_request(req, fp, code, msg, headers, resolved_url)

    opener = urllib.request.build_opener(_AmoSafeRedirectHandler())
    req = urllib.request.Request(dl_url, headers={"User-Agent": f"browser-sessions/{TOOL_VERSION}"})
    with opener.open(req, timeout=25.0) as resp:
        final_url = getattr(resp, "geturl", lambda: dl_url)()
        if not _is_allowed_amo_https_url(str(final_url)):
            raise MigrationError("AMO 下载最终地址不在官方白名单内", "amo_untrusted_host")
        raw_xpi = resp.read(_AMO_MAX_XPI_BYTES + 1)
    if len(raw_xpi) > _AMO_MAX_XPI_BYTES:
        raise MigrationError(f"AMO 拓展包体积超过 100 MiB 安全上限 ({dest_xpi.name})", "xpi_too_large")
    if len(raw_xpi) < 64 or raw_xpi[:2] != b"PK":
        return False
    actual = hashlib.sha256(raw_xpi).hexdigest().lower()
    if actual != exp_digest:
        raise MigrationError(f"AMO 拓展包 SHA-256 校验不匹配 ({dest_xpi.name})", "xpi_hash_mismatch")
    dest_xpi.parent.mkdir(parents=True, exist_ok=True)
    tmp_p = dest_xpi.parent / f".{dest_xpi.name}.tmp-{os.getpid()}"
    tmp_p.write_bytes(raw_xpi)
    if os.name != "nt":
        tmp_p.chmod(0o644)
    os.replace(tmp_p, dest_xpi)
    return True


_CHROMIUM_ONLY_MANIFEST_KEYS: Tuple[str, ...] = (
    "key",
    "update_url",
    "differential_fingerprint",
    "minimum_chrome_version",
    "version_name",
    "externally_connectable",
    "tts_engine",
    "file_browser_handlers",
    "nacl_modules",
    "platforms",
    "requirements",
    "offscreen",
    "storage",
)

_CHROMIUM_ONLY_PERMISSIONS: Set[str] = {
    "contentSettings",
    "debugger",
    "sidePanel",
    "offscreen",
    "background",
    "system.cpu",
    "system.memory",
    "system.storage",
    "system.display",
    "favicon",
    "gcm",
    "tabCapture",
    "desktopCapture",
    "pageCapture",
    "printing",
    "printingMetrics",
    "processes",
    "ttsEngine",
    "vpnProvider",
    "wallpaper",
    "certificateProvider",
    "documentScan",
    "fileBrowserHandler",
    "fileSystemProvider",
    "loginState",
    "platformKeys",
    "power",
    "serial",
    "hid",
    "usb",
    "bluetooth",
}


def _norm_zip_rel_path(val: Any) -> Any:
    if not isinstance(val, str):
        return val
    s = val.strip()
    if s.startswith(("http://", "https://", "data:", "moz-extension://", "chrome-extension://")):
        return s
    parts = [seg for seg in s.replace("\\", "/").split("/") if seg and seg != "."]
    if not parts or any(seg == ".." for seg in parts):
        return ""
    return "/".join(parts)


def _can_repack_chromium_ext_for_gecko(src_dir: Any, *, is_unpacked: bool = False) -> bool:
    if not src_dir:
        return False
    p = Path(src_dir)
    mf_p = p / "manifest.json"
    if not mf_p.is_file():
        return False
    try:
        mf = json.loads(mf_p.read_text(encoding="utf-8", errors="replace"))
        if not isinstance(mf, dict):
            return False
        if mf.get("nacl_modules") or mf.get("tts_engine") or mf.get("sandbox") or (mf.get("devtools_page") and not (
            mf.get("action") or mf.get("browser_action") or mf.get("content_scripts") or mf.get("background")
        )):
            return False
        if not is_unpacked and mf.get("oauth2"):
            return False
        perms = {str(x) for x in (mf.get("permissions") or []) if isinstance(x, str)}
        bg = mf.get("background") if isinstance(mf.get("background"), dict) else {}
        bg_candidates: List[Path] = [p / "background.js"]
        sw_s = bg.get("service_worker")
        if isinstance(sw_s, str) and sw_s.strip():
            bg_candidates.append(p / str(_norm_zip_rel_path(sw_s)))
        for sc_s in (bg.get("scripts") or []):
            if isinstance(sc_s, str) and sc_s.strip():
                bg_candidates.append(p / str(_norm_zip_rel_path(sc_s)))
        has_browser_shim = False
        for bp_f in bg_candidates:
            if bp_f.is_file():
                head_txt = bp_f.read_text(encoding="utf-8", errors="ignore")[:8192]
                if "globalThis.browser" in head_txt or "browser.runtime" in head_txt:
                    has_browser_shim = True
                    break
        hard_chrome_perms = {"debugger", "offscreen", "tabCapture", "desktopCapture"}
        if not is_unpacked:
            hard_chrome_perms = hard_chrome_perms | {"declarativeContent", "ttsEngine", "vpnProvider", "proxy"}
        if (perms & hard_chrome_perms) and not has_browser_shim:
            return False
        return True
    except Exception:
        return False


def _transcode_chromium_manifest_for_gecko(
    raw_mf: Dict[str, Any],
    gecko_id: str,
    src_dir: Optional[Path] = None,
) -> Dict[str, Any]:
    """Transcode a Chromium MV2/MV3 `manifest.json` into a valid Firefox/Gecko WebExtension manifest."""
    mf = json.loads(json.dumps(raw_mf))

    if isinstance(mf.get("side_panel"), dict) and mf["side_panel"].get("default_path") and "sidebar_action" not in mf:
        sp_path = _norm_zip_rel_path(mf["side_panel"]["default_path"])
        if isinstance(sp_path, str) and sp_path:
            mf["sidebar_action"] = {
                "default_panel": sp_path,
                "default_title": str(mf.get("name") or ""),
            }
    mf.pop("side_panel", None)

    for ck in _CHROMIUM_ONLY_MANIFEST_KEYS:
        mf.pop(ck, None)

    if mf.get("incognito") == "split":
        mf.pop("incognito", None)

    bg = mf.get("background")
    if isinstance(bg, dict):
        bg = dict(bg)
        sw = bg.pop("service_worker", None)
        if isinstance(sw, str) and sw.strip():
            sw_rel = _norm_zip_rel_path(sw)
            if sw_rel and not bg.get("scripts"):
                bg["scripts"] = [sw_rel]
            sw_fp = (src_dir / sw_rel) if (src_dir is not None and sw_rel) else None
            if (
                "type" not in bg
                and sw_fp is not None
                and not sw_fp.is_symlink()
                and sw_fp.is_file()
                and sw_fp.resolve().is_relative_to(src_dir.resolve())
            ):
                try:
                    sw_head = sw_fp.read_text(encoding="utf-8", errors="ignore")[:524288]
                    if re.search(r"^\s*(?:import\s+(?:[\w*{]|['\"])|export\s+)", sw_head, re.MULTILINE):
                        bg["type"] = "module"
                except Exception:
                    pass
        if isinstance(bg.get("scripts"), list):
            bg["scripts"] = [_norm_zip_rel_path(x) for x in bg["scripts"] if isinstance(x, str) and x.strip()]
        if isinstance(bg.get("page"), str):
            bg["page"] = _norm_zip_rel_path(bg["page"])
        if int(mf.get("manifest_version") or 2) >= 3:
            bg.pop("persistent", None)
        mf["background"] = bg

    if isinstance(mf.get("icons"), dict):
        mf["icons"] = {str(k): _norm_zip_rel_path(v) for k, v in mf["icons"].items()}

    for act_key in ("action", "browser_action", "page_action", "sidebar_action"):
        act = mf.get(act_key)
        if isinstance(act, dict):
            act = dict(act)
            for p_field in ("default_popup", "default_panel"):
                if isinstance(act.get(p_field), str):
                    act[p_field] = _norm_zip_rel_path(act[p_field])
            di = act.get("default_icon")
            if isinstance(di, str):
                act["default_icon"] = _norm_zip_rel_path(di)
            elif isinstance(di, dict):
                act["default_icon"] = {str(k): _norm_zip_rel_path(v) for k, v in di.items()}
            ti = act.get("theme_icons")
            if isinstance(ti, list):
                new_ti = []
                for elem in ti:
                    if isinstance(elem, dict):
                        ec = dict(elem)
                        for tk in ("light", "dark"):
                            if isinstance(ec.get(tk), str):
                                ec[tk] = _norm_zip_rel_path(ec[tk])
                        new_ti.append(ec)
                act["theme_icons"] = new_ti
            mf[act_key] = act

    for p_top in ("options_page", "devtools_page"):
        if isinstance(mf.get(p_top), str):
            mf[p_top] = _norm_zip_rel_path(mf[p_top])
    if isinstance(mf.get("options_ui"), dict):
        oui = dict(mf["options_ui"])
        if isinstance(oui.get("page"), str):
            oui["page"] = _norm_zip_rel_path(oui["page"])
        oui.pop("chrome_style", None)
        mf["options_ui"] = oui

    if isinstance(mf.get("content_scripts"), list):
        new_cs = []
        for cs in mf["content_scripts"]:
            if not isinstance(cs, dict):
                continue
            csc = dict(cs)
            for arr_k in ("js", "css"):
                if isinstance(csc.get(arr_k), list):
                    csc[arr_k] = [_norm_zip_rel_path(x) for x in csc[arr_k] if isinstance(x, str)]
            new_cs.append(csc)
        mf["content_scripts"] = new_cs

    if isinstance(mf.get("web_accessible_resources"), list):
        new_war = []
        for entry in mf["web_accessible_resources"]:
            if isinstance(entry, str):
                new_war.append(_norm_zip_rel_path(entry))
            elif isinstance(entry, dict):
                ec = dict(entry)
                if isinstance(ec.get("resources"), list):
                    ec["resources"] = [_norm_zip_rel_path(x) for x in ec["resources"] if isinstance(x, str)]
                ec.pop("use_dynamic_url", None)
                new_war.append(ec)
        mf["web_accessible_resources"] = new_war

    dnr = mf.get("declarative_net_request")
    if isinstance(dnr, dict) and isinstance(dnr.get("rule_resources"), list):
        dnr_c = dict(dnr)
        new_rr = []
        for rr in dnr["rule_resources"]:
            if isinstance(rr, dict):
                rrc = dict(rr)
                if isinstance(rrc.get("path"), str):
                    rrc["path"] = _norm_zip_rel_path(rrc["path"])
                new_rr.append(rrc)
        dnr_c["rule_resources"] = new_rr
        mf["declarative_net_request"] = dnr_c

    had_user_scripts_perm = isinstance(mf.get("permissions"), list) and any(
        p == "userScripts" for p in mf["permissions"]
    )
    for perm_field in ("permissions", "optional_permissions"):
        plist = mf.get(perm_field)
        if isinstance(plist, list):
            cleaned_p = [
                p for p in plist
                if isinstance(p, str)
                and p not in _CHROMIUM_ONLY_PERMISSIONS
                and not p.startswith("enterprise.")
                and not (perm_field == "permissions" and p == "userScripts")
            ]
            mf[perm_field] = cleaned_p
    if had_user_scripts_perm:
        opt_p = list(mf.get("optional_permissions") or [])
        if "userScripts" not in opt_p:
            opt_p.append("userScripts")
        mf["optional_permissions"] = opt_p

    if src_dir is not None:
        loc_root = src_dir / "_locales"
        valid_locs = sorted([
            d.name for d in loc_root.iterdir()
            if d.is_dir() and not d.name.startswith(".") and (d / "messages.json").is_file()
        ]) if loc_root.is_dir() else []
        if not valid_locs:
            mf.pop("default_locale", None)
        else:
            cur_dl = str(mf.get("default_locale") or "").strip()
            if not cur_dl or cur_dl not in valid_locs:
                mf["default_locale"] = "en" if "en" in valid_locs else ("zh_CN" if "zh_CN" in valid_locs else valid_locs[0])

    mv_num = int(mf.get("manifest_version") or 2)
    raw_csp = mf.get("content_security_policy")
    if mv_num >= 3 and isinstance(raw_csp, str):
        mf["content_security_policy"] = {"extension_pages": raw_csp}
    elif mv_num < 3 and isinstance(raw_csp, dict):
        ep_csp = raw_csp.get("extension_pages")
        if isinstance(ep_csp, str) and ep_csp.strip():
            mf["content_security_policy"] = ep_csp
        else:
            mf.pop("content_security_policy", None)

    raw_cmds = mf.get("commands")
    if isinstance(raw_cmds, dict):
        cmds_c = dict(raw_cmds)
        if mv_num >= 3 and "_execute_browser_action" in cmds_c:
            eba = cmds_c.pop("_execute_browser_action")
            cmds_c.setdefault("_execute_action", eba)
        elif mv_num < 3 and "_execute_action" in cmds_c:
            ea = cmds_c.pop("_execute_action")
            cmds_c.setdefault("_execute_browser_action", ea)
        mf["commands"] = cmds_c

    bss = dict(mf.get("browser_specific_settings") or {})
    g_sub = dict(bss.get("gecko") or {})
    g_sub["id"] = gecko_id
    bss["gecko"] = g_sub
    mf["browser_specific_settings"] = bss
    return mf


def _synthesize_local_gecko_id(item: Dict[str, Any]) -> str:
    slug_base = re.sub(r"[^a-z0-9]+", "-", str(item.get("name") or "").lower()).strip("-")
    if not slug_base:
        sid = re.sub(r"[^a-z0-9]+", "", str(item.get("source_id") or "").lower())[:12] or "unpacked"
        slug_base = f"crx-{sid}"
    return f"{slug_base}@migrated.local"


def _package_unpacked_dir_as_xpi(src_dir: Path, gecko_id: str, dest_xpi: Path) -> bool:
    mf_path = src_dir / "manifest.json"
    if not mf_path.is_file():
        return False
    raw_mf = json.loads(mf_path.read_text(encoding="utf-8", errors="replace"))
    mf = _transcode_chromium_manifest_for_gecko(raw_mf, gecko_id, src_dir=src_dir)
    skip_locales = not bool(mf.get("default_locale"))
    dest_xpi.parent.mkdir(parents=True, exist_ok=True)
    tmp_p = dest_xpi.parent / f".{dest_xpi.name}.tmp-{os.getpid()}"
    with zipfile.ZipFile(tmp_p, "w", compression=zipfile.ZIP_DEFLATED) as zf:
        zf.writestr("manifest.json", json.dumps(mf, indent=2, ensure_ascii=False).encode("utf-8"))
        for rp, dnames, fnames in os.walk(src_dir):
            dnames[:] = [
                d for d in dnames
                if d not in ("_metadata", "META-INF")
                and not (skip_locales and d == "_locales")
                and not d.startswith(".")
            ]
            for fn in sorted(fnames):
                fp = Path(rp) / fn
                if fp.is_symlink():
                    continue
                try:
                    if not fp.resolve().is_relative_to(src_dir.resolve()):
                        continue
                except OSError:
                    continue
                rel = fp.relative_to(src_dir).as_posix()
                if rel in ("manifest.json", "manifest.fingerprint") or fn.startswith("."):
                    continue
                zf.write(fp, rel)
    if os.name != "nt":
        tmp_p.chmod(0o644)
    os.replace(tmp_p, dest_xpi)
    return True


def _filter_selected_raw_extensions(
    raw_items: Sequence[Dict[str, Any]],
    selected_extension_ids: Optional[Sequence[str]],
) -> List[Dict[str, Any]]:
    if selected_extension_ids is None:
        return list(raw_items)
    wanted = {str(x).strip().lower() for x in selected_extension_ids if str(x).strip()}
    if not wanted:
        return []
    out: List[Dict[str, Any]] = []
    for item in raw_items:
        sid = str(item.get("source_id") or "").lower()
        nm = str(item.get("name") or "").lower()
        if sid in wanted or nm in wanted or any(w in nm for w in wanted if len(w) >= 4):
            out.append(item)
    return out


def plan_gecko_extension_backup_targets(
    src_ep: Optional[ResolvedEndpoint],
    zen_prof: ZenProfileInfo,
    *,
    source_profile_filters: Sequence[str] = (),
    bundle_data: Optional[Dict[str, Any]] = None,
    selected_extension_ids: Optional[Sequence[str]] = None,
) -> Tuple[List[str], List[str]]:
    raw_items = _filter_selected_raw_extensions(
        _collect_source_extensions_raw(src_ep, source_profile_filters=source_profile_filters, bundle_data=bundle_data),
        selected_extension_ids,
    )
    peer_idx = _get_local_peer_extension_index()
    existing_uuids = _parse_gecko_uuids_from_prefs(zen_prof.path)
    touched_dirs: List[str] = []
    touched_xpis: List[str] = []
    for item in raw_items:
        gid, _, _, _ = _match_extension_to_target(item, "gecko", peer_idx)
        if not gid and (item.get("is_unpacked") or _can_repack_chromium_ext_for_gecko(item.get("ext_dir"), is_unpacked=bool(item.get("is_unpacked")))):
            gid = _synthesize_local_gecko_id(item)
        if gid and _is_safe_gecko_addon_id(gid):
            touched_xpis.append(f"{gid}.xpi")
            uid = existing_uuids.get(gid)
            if uid:
                touched_dirs.append(f"moz-extension+++{uid}")
                touched_dirs.append(f"moz-extension+++{uid}^userContextId=4294967295")
    return touched_dirs, touched_xpis


def plan_chromium_extension_backup_targets(
    src_ep: Optional[ResolvedEndpoint],
    target_profile: ArcProfileInfo,
    target_root: Path,
    *,
    source_profile_filters: Sequence[str] = (),
    bundle_data: Optional[Dict[str, Any]] = None,
    selected_extension_ids: Optional[Sequence[str]] = None,
) -> Tuple[List[str], List[str], List[Path]]:
    raw_items = _filter_selected_raw_extensions(
        _collect_source_extensions_raw(src_ep, source_profile_filters=source_profile_filters, bundle_data=bundle_data),
        selected_extension_ids,
    )
    peer_idx = _get_local_peer_extension_index()
    ud = target_root / "User Data" if (target_root / "User Data").is_dir() else target_root
    idb_dirs: List[str] = []
    ext_ids: List[str] = []
    desc_paths: List[Path] = []
    for item in raw_items:
        cid, _, _, _ = _match_extension_to_target(item, "chromium", peer_idx)
        if not _is_valid_chromium_ext_id(cid):
            continue
        ext_ids.append(cid)
        idb_dirs.append(f"chrome-extension_{cid}_0.indexeddb.leveldb")
        idb_dirs.append(f"chrome-extension_{cid}_0.indexeddb.blob")
        desc_paths.append(ud / "External Extensions" / f"{cid}.json")
        if ud != target_root:
            desc_paths.append(target_root / "External Extensions" / f"{cid}.json")
        if item.get("is_unpacked"):
            desc_paths.append(ud / "Migrated Unpacked Extensions" / cid)
    if ext_ids:
        desc_paths.append(ud / "Migrated Extensions" / "install_pending_extensions.html")
    return idb_dirs, ext_ids, desc_paths


def _gecko_webext_idb_v27_tables_ddl(idb_user_ver: int) -> str:
    return f"""
    PRAGMA page_size = 4096;
    PRAGMA auto_vacuum = 2;
    PRAGMA user_version = {int(idb_user_ver)};
    CREATE TABLE database( name TEXT PRIMARY KEY, origin TEXT NOT NULL, version INTEGER NOT NULL DEFAULT 0, last_vacuum_time INTEGER NOT NULL DEFAULT 0, last_analyze_time INTEGER NOT NULL DEFAULT 0, last_vacuum_size INTEGER NOT NULL DEFAULT 0) WITHOUT ROWID;
    CREATE TABLE object_store( id INTEGER PRIMARY KEY, auto_increment INTEGER NOT NULL DEFAULT 0, name TEXT NOT NULL, key_path TEXT);
    CREATE TABLE object_store_index( id INTEGER PRIMARY KEY, object_store_id INTEGER NOT NULL, name TEXT NOT NULL, key_path TEXT NOT NULL, unique_index INTEGER NOT NULL, multientry INTEGER NOT NULL, locale TEXT, is_auto_locale BOOLEAN NOT NULL, FOREIGN KEY (object_store_id) REFERENCES object_store(id) );
    CREATE TABLE object_data( object_store_id INTEGER NOT NULL, key BLOB NOT NULL, index_data_values BLOB DEFAULT NULL, file_ids TEXT, data BLOB NOT NULL, PRIMARY KEY (object_store_id, key), FOREIGN KEY (object_store_id) REFERENCES object_store(id) ) WITHOUT ROWID;
    CREATE TABLE index_data( index_id INTEGER NOT NULL, value BLOB NOT NULL, object_data_key BLOB NOT NULL, object_store_id INTEGER NOT NULL, value_locale BLOB, PRIMARY KEY (index_id, value, object_data_key), FOREIGN KEY (index_id) REFERENCES object_store_index(id) , FOREIGN KEY (object_store_id, object_data_key) REFERENCES object_data(object_store_id, key) ) WITHOUT ROWID;
    CREATE INDEX index_data_value_locale_index ON index_data (index_id, value_locale, object_data_key, value) WHERE value_locale IS NOT NULL;
    CREATE TABLE unique_index_data( index_id INTEGER NOT NULL, value BLOB NOT NULL, object_store_id INTEGER NOT NULL, object_data_key BLOB NOT NULL, value_locale BLOB, PRIMARY KEY (index_id, value), FOREIGN KEY (index_id) REFERENCES object_store_index(id) , FOREIGN KEY (object_store_id, object_data_key) REFERENCES object_data(object_store_id, key) ) WITHOUT ROWID;
    CREATE INDEX unique_index_data_value_locale_index ON unique_index_data (index_id, value_locale, object_data_key, value) WHERE value_locale IS NOT NULL;
    CREATE TABLE file (id INTEGER PRIMARY KEY, refcount INTEGER NOT NULL);
    """


_GECKO_WEBEXT_IDB_V27_TRIGGERS_DDL = """
CREATE TRIGGER object_data_insert_trigger AFTER INSERT ON object_data FOR EACH ROW WHEN NEW.file_ids IS NOT NULL BEGIN SELECT update_refcount(NULL, NEW.file_ids); END;
CREATE TRIGGER object_data_update_trigger AFTER UPDATE OF file_ids ON object_data FOR EACH ROW WHEN OLD.file_ids IS NOT NULL OR NEW.file_ids IS NOT NULL BEGIN SELECT update_refcount(OLD.file_ids, NEW.file_ids); END;
CREATE TRIGGER object_data_delete_trigger AFTER DELETE ON object_data FOR EACH ROW WHEN OLD.file_ids IS NOT NULL BEGIN SELECT update_refcount(OLD.file_ids, NULL); END;
CREATE TRIGGER file_update_trigger AFTER UPDATE ON file FOR EACH ROW WHEN NEW.refcount = 0 BEGIN DELETE FROM file WHERE id = OLD.id; END;
"""


def _ensure_gecko_idb_v27_schema_repaired(sq_path: Path, *, fallback_user_ver: int = 432) -> bool:
    """Detect & losslessly self-heal Gecko IndexedDB SQLite files created with legacy `auto_locale BOOLEAN`
    (or missing v27 `is_auto_locale BOOLEAN NOT NULL`, partial locale indexes, or `update_refcount` triggers)."""
    if not sq_path.is_file():
        return False
    conn_ro = sqlite3.connect(str(sq_path), timeout=10.0)
    try:
        idx_cols = {str(r[1]) for r in conn_ro.execute("PRAGMA table_info(object_store_index)").fetchall()}
        if not idx_cols:
            return False
        trig_names = {
            str(r[0])
            for r in conn_ro.execute("SELECT name FROM sqlite_master WHERE type='trigger'").fetchall()
        }
        has_is_auto = "is_auto_locale" in idx_cols and "auto_locale" not in idx_cols
        has_all_trigs = {
            "object_data_insert_trigger",
            "object_data_update_trigger",
            "object_data_delete_trigger",
            "file_update_trigger",
        }.issubset(trig_names)
        if has_is_auto and has_all_trigs:
            return False
        cur_uv = int(conn_ro.execute("PRAGMA user_version").fetchone()[0] or 0) or int(fallback_user_ver)
        db_rows = conn_ro.execute(
            "SELECT name, origin, version, last_vacuum_time, last_analyze_time, last_vacuum_size FROM database"
        ).fetchall()
        os_rows = conn_ro.execute("SELECT id, auto_increment, name, key_path FROM object_store").fetchall()
        auto_col = "is_auto_locale" if "is_auto_locale" in idx_cols else ("auto_locale" if "auto_locale" in idx_cols else "0")
        osi_rows = conn_ro.execute(
            f"SELECT id, object_store_id, name, key_path, unique_index, multientry, locale, COALESCE({auto_col}, 0) FROM object_store_index"
        ).fetchall()
        od_rows = conn_ro.execute(
            "SELECT object_store_id, key, index_data_values, file_ids, data FROM object_data"
        ).fetchall()
        id_rows = conn_ro.execute(
            "SELECT index_id, value, object_data_key, object_store_id, value_locale FROM index_data"
        ).fetchall()
        uid_rows = conn_ro.execute(
            "SELECT index_id, value, object_store_id, object_data_key, value_locale FROM unique_index_data"
        ).fetchall()
        file_rows = conn_ro.execute("SELECT id, refcount FROM file").fetchall()
    except Exception:
        return False
    finally:
        conn_ro.close()

    tmp_sq = sq_path.parent / f".{sq_path.name}.v27fix-{os.getpid()}"
    tmp_sq.unlink(missing_ok=True)
    conn_new = sqlite3.connect(str(tmp_sq), timeout=10.0)
    conn_new.create_function("update_refcount", 2, lambda a, b: None)
    try:
        conn_new.executescript(_gecko_webext_idb_v27_tables_ddl(cur_uv))
        if db_rows:
            conn_new.executemany(
                "INSERT INTO database(name, origin, version, last_vacuum_time, last_analyze_time, last_vacuum_size) VALUES (?, ?, ?, ?, ?, ?)",
                db_rows,
            )
        if os_rows:
            conn_new.executemany(
                "INSERT INTO object_store(id, auto_increment, name, key_path) VALUES (?, ?, ?, ?)",
                os_rows,
            )
        if osi_rows:
            conn_new.executemany(
                "INSERT INTO object_store_index(id, object_store_id, name, key_path, unique_index, multientry, locale, is_auto_locale) VALUES (?, ?, ?, ?, ?, ?, ?, ?)",
                osi_rows,
            )
        if od_rows:
            conn_new.executemany(
                "INSERT INTO object_data(object_store_id, key, index_data_values, file_ids, data) VALUES (?, ?, ?, ?, ?)",
                od_rows,
            )
        if id_rows:
            conn_new.executemany(
                "INSERT INTO index_data(index_id, value, object_data_key, object_store_id, value_locale) VALUES (?, ?, ?, ?, ?)",
                id_rows,
            )
        if uid_rows:
            conn_new.executemany(
                "INSERT INTO unique_index_data(index_id, value, object_store_id, object_data_key, value_locale) VALUES (?, ?, ?, ?, ?)",
                uid_rows,
            )
        if file_rows:
            conn_new.executemany("INSERT INTO file(id, refcount) VALUES (?, ?)", file_rows)
        conn_new.executescript(_GECKO_WEBEXT_IDB_V27_TRIGGERS_DDL)
        conn_new.commit()
    finally:
        conn_new.close()

    if os.name != "nt":
        tmp_sq.chmod(0o600)
    for side in ("-wal", "-shm"):
        Path(str(sq_path) + side).unlink(missing_ok=True)
    os.replace(tmp_sq, sq_path)
    return True


def _repair_all_broken_gecko_ext_idb_schemas(zen_prof: ZenProfileInfo, *, fallback_user_ver: int = 432) -> int:
    default_root = zen_prof.path / "storage" / "default"
    if not default_root.is_dir():
        return 0
    repaired = 0
    for sq_p in sorted(default_root.glob("moz-extension+++*/idb/*.sqlite")):
        if _ensure_gecko_idb_v27_schema_repaired(sq_p, fallback_user_ver=fallback_user_ver):
            mv2_p = sq_p.parent.parent / ".metadata-v2"
            if mv2_p.is_file():
                try:
                    mv2_p.write_bytes(strip_gecko_metadata_v2_usage_trailer(mv2_p.read_bytes()))
                except Exception:
                    pass
            repaired += 1
    return repaired


def _write_gecko_webext_storage_local_sqlite(
    zen_prof: ZenProfileInfo,
    uuid_str: str,
    kv_dict: Dict[str, Any],
    *,
    conflict_policy: str,
    now_us: int,
    idb_user_ver: int,
) -> int:
    origin_suffix = "^userContextId=4294967295"
    full_origin = f"moz-extension://{uuid_str}{origin_suffix}"
    group_str = f"{uuid_str}{origin_suffix}"
    mdir = zen_prof.path / "storage" / "default" / f"moz-extension+++{uuid_str}{origin_suffix}"
    sq_path = mdir / "idb" / "3647222921wleabcEoxlt-eengsairo.sqlite"
    if not kv_dict:
        if conflict_policy == "overwrite" and sq_path.is_file():
            _ensure_gecko_idb_v27_schema_repaired(sq_path, fallback_user_ver=idb_user_ver)
            conn_clr = sqlite3.connect(str(sq_path), timeout=10.0)
            conn_clr.create_function("update_refcount", 2, lambda a, b: None)
            try:
                conn_clr.execute("DELETE FROM object_data WHERE object_store_id = 1")
                conn_clr.execute("DELETE FROM file")
                conn_clr.commit()
            finally:
                conn_clr.close()
            fdir_old = sq_path.with_suffix(".files")
            if fdir_old.is_dir():
                shutil.rmtree(fdir_old, ignore_errors=True)
            for side in ("-wal", "-shm"):
                Path(str(sq_path) + side).unlink(missing_ok=True)
        return 0
    (mdir / "idb").mkdir(parents=True, exist_ok=True)
    mv2_p = mdir / ".metadata-v2"
    if mv2_p.is_file():
        mv2_p.write_bytes(strip_gecko_metadata_v2_usage_trailer(mv2_p.read_bytes()))
    else:
        mv2_p.write_bytes(
            build_gecko_metadata_v2(
                timestamp_us=now_us,
                suffix=origin_suffix,
                group=group_str,
                full_origin=full_origin,
            )
        )

    is_new = not sq_path.is_file()
    if not is_new:
        _ensure_gecko_idb_v27_schema_repaired(sq_path, fallback_user_ver=idb_user_ver)
    conn = sqlite3.connect(str(sq_path), timeout=10.0)
    conn.create_function("update_refcount", 2, lambda a, b: None)
    written = 0
    try:
        if is_new:
            conn.executescript(_gecko_webext_idb_v27_tables_ddl(idb_user_ver) + _GECKO_WEBEXT_IDB_V27_TRIGGERS_DDL)
            conn.execute(
                "INSERT OR REPLACE INTO database(name, origin, version, last_vacuum_time, last_analyze_time, last_vacuum_size) VALUES (?, ?, 1, 0, 0, 0)",
                ("webExtensions-storage-local", full_origin),
            )
            conn.execute("INSERT OR REPLACE INTO object_store(id, auto_increment, name, key_path) VALUES (1, 0, 'storage-local-data', NULL)")

        existing_keys: Set[bytes] = {bytes(r[0]) for r in conn.execute("SELECT key FROM object_data WHERE object_store_id = 1").fetchall()}
        if conflict_policy == "overwrite" and existing_keys:
            conn.execute("DELETE FROM object_data WHERE object_store_id = 1")
            conn.execute("DELETE FROM file")
            fdir_old = sq_path.with_suffix(".files")
            if fdir_old.is_dir():
                shutil.rmtree(fdir_old, ignore_errors=True)
            existing_keys.clear()

        for k_str, val in sorted(kv_dict.items()):
            ek = encode_gecko_idb_key(str(k_str))
            if conflict_policy == "skip" and ek in existing_keys:
                continue
            sc_bytes = encode_spidermonkey_structured_clone(val)
            comp_bytes = snappy_compress(sc_bytes)
            conn.execute(
                "INSERT OR REPLACE INTO object_data(object_store_id, key, index_data_values, file_ids, data) VALUES (1, ?, NULL, NULL, ?)",
                (ek, comp_bytes),
            )
            written += 1
        conn.commit()
        try:
            conn.execute("PRAGMA wal_checkpoint(TRUNCATE)")
        except sqlite3.Error:
            pass
    finally:
        conn.close()
    for side in ("-wal", "-shm"):
        Path(str(sq_path) + side).unlink(missing_ok=True)
    return written


def _upsert_gecko_storage_sync(zen_prof: ZenProfileInfo, sync_entries: Dict[str, Dict[str, Any]], *, conflict_policy: str) -> int:
    if not sync_entries:
        return 0
    sync_sq = zen_prof.path / "storage-sync-v2.sqlite"
    is_new_sync = not sync_sq.is_file()
    conn = sqlite3.connect(str(sync_sq), timeout=10.0)
    written_keys = 0
    try:
        if is_new_sync:
            conn.execute("PRAGMA page_size = 32768")
        conn.executescript(
            """
            CREATE TABLE IF NOT EXISTS storage_sync_data (
                ext_id TEXT NOT NULL PRIMARY KEY,
                data TEXT,
                sync_change_counter INTEGER NOT NULL DEFAULT 1
            );
            CREATE TABLE IF NOT EXISTS storage_sync_mirror (
                guid TEXT NOT NULL PRIMARY KEY,
                ext_id TEXT UNIQUE,
                data TEXT,
                CHECK((ext_id IS NULL AND data IS NULL) OR (ext_id IS NOT NULL AND data IS NOT NULL))
            );
            CREATE TABLE IF NOT EXISTS meta (
                key TEXT PRIMARY KEY,
                value NOT NULL
            ) WITHOUT ROWID;
            """
        )
        cur_sync_uv = int(conn.execute("PRAGMA user_version").fetchone()[0] or 0)
        if cur_sync_uv == 0:
            conn.execute("PRAGMA user_version = 2")
        for aid, incoming_dict in sorted(sync_entries.items()):
            if not incoming_dict:
                if conflict_policy == "overwrite":
                    conn.execute("DELETE FROM storage_sync_data WHERE ext_id = ?", (aid,))
                    conn.execute("DELETE FROM storage_sync_mirror WHERE ext_id = ?", (aid,))
                continue
            row = conn.execute("SELECT data, sync_change_counter FROM storage_sync_data WHERE ext_id = ?", (aid,)).fetchone()
            existing_dict: Dict[str, Any] = {}
            counter = 1
            if row and row[0]:
                counter = int(row[1] or 1) + 1
                try:
                    p = json.loads(str(row[0]))
                    if isinstance(p, dict):
                        existing_dict = p
                except Exception:
                    pass
            if conflict_policy == "skip" and existing_dict:
                merged = dict(incoming_dict)
                merged.update(existing_dict)
            else:
                merged = dict(incoming_dict)
            conn.execute(
                "INSERT INTO storage_sync_data(ext_id, data, sync_change_counter) VALUES (?, ?, ?) "
                "ON CONFLICT(ext_id) DO UPDATE SET data = excluded.data, sync_change_counter = excluded.sync_change_counter",
                (aid, _json_dumps_utf8_safe(merged), counter),
            )
            written_keys += len(merged)
        conn.commit()
        try:
            conn.execute("PRAGMA wal_checkpoint(TRUNCATE)")
        except sqlite3.Error:
            pass
    finally:
        conn.close()
    for sfx in ("-wal", "-shm"):
        Path(str(sync_sq) + sfx).unlink(missing_ok=True)
    return written_keys


def _record_dynamic_gecko_backup_creations(
    backup_dir: Optional[Path],
    created_rel_files: Sequence[str],
    created_ls_dirs: Sequence[str],
) -> None:
    """Append newly created `.xpi` or `moz-extension+++<uuid>` storage dirs (discovered dynamically via AMO/repack) to `backup_dir/manifest.json` so rollback removes them cleanly."""
    if backup_dir is None:
        return
    mf_p = backup_dir / "manifest.json"
    if not mf_p.is_file():
        return
    try:
        manifest = json.loads(mf_p.read_text(encoding="utf-8"))
        files_list = list(manifest.get("files") or [])
        known_files = {str(e.get("name")) for e in files_list if isinstance(e, dict)}
        changed = False
        for rel in sorted(set(created_rel_files)):
            if rel and rel not in known_files:
                files_list.append({"name": rel, "existed": False})
                known_files.add(rel)
                changed = True
        ls_list = list(manifest.get("ls_origins") or [])
        known_ls = {str(e.get("dir_name")) for e in ls_list if isinstance(e, dict)}
        for dn in sorted(set(created_ls_dirs)):
            if dn and dn not in known_ls:
                ls_list.append({"dir_name": dn, "existed": False})
                known_ls.add(dn)
                changed = True
        if changed:
            manifest["files"] = files_list
            manifest["ls_origins"] = ls_list
            tmp_m = backup_dir / f".manifest.json.tmp-{os.getpid()}"
            tmp_m.write_text(json.dumps(manifest, indent=2, ensure_ascii=False), encoding="utf-8")
            if os.name != "nt":
                tmp_m.chmod(0o600)
            os.replace(tmp_m, mf_p)
    except Exception:
        pass


def _read_xpi_manifest_dict(xpi_path: Path) -> Dict[str, Any]:
    if not xpi_path.is_file():
        return {}
    try:
        with zipfile.ZipFile(xpi_path, "r") as zf:
            if "manifest.json" in zf.namelist():
                d = json.loads(zf.read("manifest.json").decode("utf-8", errors="replace"))
                return d if isinstance(d, dict) else {}
    except Exception:
        pass
    return {}


def _build_gecko_disabled_addon_stub(
    gid: str,
    xpi_dst: Path,
    item: Dict[str, Any],
    xpi_mf: Dict[str, Any],
    now_ms_int: int,
) -> Dict[str, Any]:
    return {
        "id": gid,
        "syncGUID": f"{{{uuid.uuid4()}}}",
        "version": str(xpi_mf.get("version") or item.get("version") or "1.0"),
        "type": "extension",
        "loader": None,
        "updateURL": None,
        "installOrigins": None,
        "manifestVersion": int(xpi_mf.get("manifest_version") or 2),
        "optionsURL": None,
        "optionsType": None,
        "optionsBrowserStyle": True,
        "aboutURL": None,
        "defaultLocale": {
            "name": str(item.get("name") or gid),
            "description": str(item.get("description") or ""),
            "creator": None,
            "developers": None,
            "translators": None,
            "contributors": None,
        },
        "visible": True,
        "active": False,
        "userDisabled": True,
        "appDisabled": False,
        "embedderDisabled": False,
        "installDate": now_ms_int,
        "updateDate": now_ms_int,
        "applyBackgroundUpdates": 1,
        "path": str(xpi_dst),
        "skinnable": False,
        "sourceURI": None,
        "releaseNotesURI": None,
        "softDisabled": False,
        "foreignInstall": True,
        "strictCompatibility": True,
        "locales": [],
        "targetApplications": [{"id": "toolkit@mozilla.org", "minVersion": None, "maxVersion": None}],
        "targetPlatforms": [],
        "signedState": 0,
        "signedTypes": [],
        "seen": True,
        "dependencies": [],
        "incognito": str(xpi_mf.get("incognito") or "spanning"),
        "userPermissions": {"permissions": [], "origins": []},
        "optionalPermissions": {"permissions": [], "origins": []},
        "requestedPermissions": {"permissions": [], "origins": []},
        "icons": {},
        "iconURL": None,
        "blocklistState": 0,
        "blocklistURL": None,
        "startupData": None,
        "hidden": False,
        "installTelemetryInfo": None,
        "recommendationState": None,
        "rootURI": f"jar:{xpi_dst.resolve().as_uri()}!/",
        "location": "app-profile",
    }


def _update_gecko_ui_customization_prefs_lines(
    lines: List[str],
    pin_widget_ids: Sequence[str],
    unpin_widget_ids: Sequence[str],
) -> List[str]:
    if not pin_widget_ids and not unpin_widget_ids:
        return lines
    out_lines: List[str] = []
    found_state = False
    for ln in lines:
        if 'user_pref("browser.uiCustomization.state",' in ln:
            found_state = True
            s = ln.find('", "')
            e = ln.rfind('");')
            if s != -1 and e != -1 and e > s + 3:
                try:
                    inner = json.loads(ln[s + 3 : e + 1])
                    state_obj = json.loads(inner)
                    if isinstance(state_obj, dict):
                        placements = state_obj.setdefault("placements", {})
                        nav_bar = list(placements.get("nav-bar") or [])
                        uea = list(placements.get("unified-extensions-area") or [])
                        seen = list(state_obj.get("seen") or [])
                        for wid in pin_widget_ids:
                            if wid in uea:
                                uea = [x for x in uea if x != wid]
                            if wid not in nav_bar:
                                if "unified-extensions-button" in nav_bar:
                                    ins_idx = nav_bar.index("unified-extensions-button")
                                    nav_bar.insert(ins_idx, wid)
                                else:
                                    nav_bar.append(wid)
                            if wid not in seen:
                                seen.append(wid)
                        for wid in unpin_widget_ids:
                            if wid in nav_bar:
                                nav_bar = [x for x in nav_bar if x != wid]
                                if wid not in uea:
                                    uea.append(wid)
                        placements["nav-bar"] = nav_bar
                        placements["unified-extensions-area"] = uea
                        state_obj["seen"] = seen
                        ln = f'user_pref("browser.uiCustomization.state", {json.dumps(json.dumps(state_obj, separators=(",", ":"), ensure_ascii=False))});'
                except Exception:
                    pass
        out_lines.append(ln)
    if not found_state and pin_widget_ids:
        dedup_pins = list(dict.fromkeys(pin_widget_ids))
        synth_state = {
            "placements": {
                "nav-bar": [
                    "back-button",
                    "forward-button",
                    "stop-reload-button",
                    "urlbar-container",
                    *dedup_pins,
                    "unified-extensions-button",
                ],
                "unified-extensions-area": list(dict.fromkeys(unpin_widget_ids)),
            },
            "seen": list(dict.fromkeys([*dedup_pins, *unpin_widget_ids])),
            "dirtyAreaCache": ["nav-bar", "unified-extensions-area"],
            "currentVersion": 20,
            "newElementCount": 0,
        }
        out_lines.append(
            f'user_pref("browser.uiCustomization.state", {json.dumps(json.dumps(synth_state, separators=(",", ":"), ensure_ascii=False))});'
        )
    return out_lines


def apply_extensions_to_gecko(
    src_ep: Optional[ResolvedEndpoint],
    zen_prof: ZenProfileInfo,
    stats: ProfileImportStats,
    *,
    source_profile_filters: Sequence[str] = (),
    bundle_data: Optional[Dict[str, Any]] = None,
    selected_extension_ids: Optional[Sequence[str]] = None,
    install_missing: bool = True,
    conflict_policy: str = "overwrite",
    now_us: int,
    dry_run: bool = False,
    backup_dir: Optional[Path] = None,
) -> List[Dict[str, Any]]:
    raw_items = _filter_selected_raw_extensions(
        _collect_source_extensions_raw(src_ep, source_profile_filters=source_profile_filters, bundle_data=bundle_data),
        selected_extension_ids,
    )
    if not raw_items:
        return []

    peer_idx = _get_local_peer_extension_index()
    uuids_map = _parse_gecko_uuids_from_prefs(zen_prof.path)
    preexisting_uuids = set(uuids_map.values())
    idb_ver = _detect_zen_idb_user_version(zen_prof)

    existing_addons_by_id: Dict[str, Dict[str, Any]] = {}
    ext_json_p = zen_prof.path / "extensions.json"
    ext_json_existed = ext_json_p.is_file()
    ext_json_obj: Optional[Dict[str, Any]] = None
    if ext_json_existed:
        try:
            ext_json_obj = json.loads(ext_json_p.read_text(encoding="utf-8", errors="replace"))
            for a in (ext_json_obj.get("addons") or []):
                if isinstance(a, dict) and a.get("id"):
                    existing_addons_by_id[str(a["id"]).lower()] = a
        except Exception:
            ext_json_obj = None

    ext_prefs_p = zen_prof.path / "extension-preferences.json"
    ext_prefs_existed = ext_prefs_p.is_file()
    ext_prefs_obj = _read_gecko_extension_preferences(zen_prof.path)
    did_touch_ext_prefs = False

    prefs_p = zen_prof.path / "prefs.js"
    prefs_raw = prefs_p.read_text(encoding="utf-8", errors="replace") if prefs_p.is_file() else ""
    allows_unsigned = 'user_pref("xpinstall.signatures.required", false)' in prefs_raw

    sync_batch: Dict[str, Dict[str, Any]] = {}
    migrated_Ids: List[str] = []
    pin_widget_ids: List[str] = []
    unpin_widget_ids: List[str] = []
    dyn_created_files: List[str] = []
    dyn_created_dirs: List[str] = []
    did_touch_xpis_or_state = False
    did_touch_storage = False
    results: List[Dict[str, Any]] = []
    now_ms_int = now_us // 1000

    for item in raw_items:
        gid, amo_slug, match_src, local_xpi = _match_extension_to_target(item, "gecko", peer_idx)
        amo_meta: Optional[Dict[str, Any]] = None
        if not gid or (install_missing and (gid.lower() not in existing_addons_by_id) and not (local_xpi and local_xpi.is_file())):
            if not dry_run:
                src_cid = str(item.get("source_id") or "") if item.get("source_engine") == "chromium" else None
                amo_meta = _lookup_amo_addon(
                    slug_or_guid=(amo_slug or gid),
                    search_name=str(item.get("name") or ""),
                    homepage_url=str(item.get("homepage_url") or ""),
                    crx_id=src_cid,
                )
                if amo_meta and not gid:
                    gid = amo_meta["guid"]
                    match_src = "amo_search"

        can_local_repack = bool(
            allows_unsigned
            and item.get("ext_dir")
            and (item.get("is_unpacked") or _can_repack_chromium_ext_for_gecko(item.get("ext_dir"), is_unpacked=bool(item.get("is_unpacked"))))
        )
        if not gid and can_local_repack:
            gid = _synthesize_local_gecko_id(item)
            match_src = "unpacked_repack" if item.get("is_unpacked") else "cws_mv3_repack"

        if not gid or not _is_safe_gecko_addon_id(gid):
            stats.extensions_skipped += 1
            results.append({"name": item["name"], "status": "skipped", "reason": "未在 Mozilla AMO 找到对应 Firefox 拓展"})
            continue

        already_rec = existing_addons_by_id.get(gid.lower())
        xpi_dst = zen_prof.path / "extensions" / f"{gid}.xpi"
        already_installed = already_rec is not None or xpi_dst.is_file()
        src_enabled = bool(item.get("enabled", True))
        src_incognito = bool(item.get("allow_incognito", False))
        src_pinned = bool(item.get("pinned", False))

        uid = uuids_map.get(gid) or str(uuid.uuid4())
        is_new_uid = uid not in preexisting_uuids

        action_status = "updated" if already_installed else "installed"
        if not already_installed:
            if not install_missing:
                stats.extensions_skipped += 1
                results.append({"name": item["name"], "target_id": gid, "status": "skipped", "reason": "目标未安装（已关闭自动安装）"})
                continue
            if not dry_run:
                installed_ok = False
                src_xpi = item.get("xpi_path") or local_xpi
                if src_xpi and Path(src_xpi).is_file():
                    xpi_dst.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copy2(src_xpi, xpi_dst)
                    if os.name != "nt":
                        xpi_dst.chmod(0o644)
                    installed_ok = True
                elif amo_meta:
                    try:
                        installed_ok = _download_verified_amo_xpi(amo_meta, xpi_dst)
                    except Exception as dl_exc:
                        stats.warnings.append(f"下载 {item['name']} (.xpi) 失败: {dl_exc}")
                if not installed_ok and can_local_repack:
                    installed_ok = _package_unpacked_dir_as_xpi(Path(item["ext_dir"]), gid, xpi_dst)

                if not installed_ok:
                    stats.extensions_skipped += 1
                    results.append({"name": item["name"], "target_id": gid, "status": "skipped", "reason": "无法获取官方签名 .xpi 安装包"})
                    continue
                dyn_created_files.append(f"extensions/{gid}.xpi")
                did_touch_xpis_or_state = True
                if not src_enabled:
                    xpi_mf_new = _read_xpi_manifest_dict(xpi_dst)
                    if ext_json_obj is None:
                        ext_json_obj = {"schemaVersion": 37, "addons": []}
                        if not ext_json_existed:
                            dyn_created_files.append("extensions.json")
                    stub = _build_gecko_disabled_addon_stub(gid, xpi_dst, item, xpi_mf_new, now_ms_int)
                    ext_json_obj.setdefault("addons", []).append(stub)
                    existing_addons_by_id[gid.lower()] = stub
            stats.extensions_installed += 1
        else:
            if not dry_run and conflict_policy != "skip":
                src_ver_t = _parse_ext_semver_tuple(str(item.get("version") or ""))
                dst_ver_s = str((already_rec or {}).get("version") or (_read_xpi_manifest_dict(xpi_dst).get("version") if xpi_dst.is_file() else "") or "")
                dst_ver_t = _parse_ext_semver_tuple(dst_ver_s)
                src_xpi_u = item.get("xpi_path") or local_xpi
                updated_pkg = False
                if can_local_repack and item.get("is_unpacked") and (conflict_policy == "overwrite" or src_ver_t >= dst_ver_t):
                    updated_pkg = _package_unpacked_dir_as_xpi(Path(item["ext_dir"]), gid, xpi_dst)
                elif src_xpi_u and Path(src_xpi_u).is_file() and src_ver_t > dst_ver_t:
                    xpi_dst.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copy2(src_xpi_u, xpi_dst)
                    if os.name != "nt":
                        xpi_dst.chmod(0o644)
                    updated_pkg = True
                if updated_pkg:
                    did_touch_xpis_or_state = True
                    if already_rec is not None and item.get("version"):
                        already_rec["version"] = str(item["version"])
                if already_rec is not None:
                    if src_enabled and already_rec.get("userDisabled") and not already_rec.get("appDisabled"):
                        already_rec["userDisabled"] = False
                        already_rec["active"] = True
                        already_rec["seen"] = True
                        did_touch_xpis_or_state = True
                    elif (not src_enabled) and (not already_rec.get("userDisabled") or already_rec.get("active")):
                        already_rec["userDisabled"] = True
                        already_rec["active"] = False
                        already_rec["seen"] = True
                        did_touch_xpis_or_state = True
                elif not src_enabled:
                    xpi_mf_stg = _read_xpi_manifest_dict(xpi_dst)
                    if ext_json_obj is None:
                        ext_json_obj = {"schemaVersion": 37, "addons": []}
                        if not ext_json_existed:
                            dyn_created_files.append("extensions.json")
                    stub = _build_gecko_disabled_addon_stub(gid, xpi_dst, item, xpi_mf_stg, now_ms_int)
                    ext_json_obj.setdefault("addons", []).append(stub)
                    existing_addons_by_id[gid.lower()] = stub
                    did_touch_xpis_or_state = True
            stats.extensions_updated += 1

        uuids_map[gid] = uid
        if not dry_run:
            xpi_mf = _read_xpi_manifest_dict(xpi_dst)
            ep_rec = dict(ext_prefs_obj.get(gid) or {})
            ep_perms = [str(x) for x in (ep_rec.get("permissions") or []) if isinstance(x, str)]
            ep_origins = [str(x) for x in (ep_rec.get("origins") or []) if isinstance(x, str)]
            ep_dc = [str(x) for x in (ep_rec.get("data_collection") or []) if isinstance(x, str)]
            new_perms = list(ep_perms)
            if src_incognito and xpi_mf.get("incognito") != "not_allowed":
                if "internal:privateBrowsingAllowed" not in new_perms:
                    new_perms.append("internal:privateBrowsingAllowed")
            elif (not src_incognito) and conflict_policy == "overwrite" and "internal:privateBrowsingAllowed" in new_perms:
                new_perms = [p for p in new_perms if p != "internal:privateBrowsingAllowed"]

            src_granted = [
                str(o).strip()
                for o in (item.get("granted_origins") or [])
                if isinstance(o, str) and _VALID_WEBEXT_ORIGIN_RE.match(str(o).strip())
            ]
            already_req_origins = [
                str(o).strip()
                for o in (((already_rec or {}).get("requestedPermissions") or {}).get("origins") or [])
                if isinstance(o, str) and _VALID_WEBEXT_ORIGIN_RE.match(str(o).strip())
            ] if int((already_rec or {}).get("manifestVersion") or 2) >= 3 else []
            mf_origins = _extract_manifest_origin_patterns(xpi_mf) if int(xpi_mf.get("manifest_version") or 2) >= 3 else []
            if mf_origins or already_req_origins or src_granted:
                base_orig = set() if (conflict_policy == "overwrite" and not already_installed) else set(ep_origins)
                new_origins = sorted(base_orig | set(mf_origins) | set(already_req_origins) | set(src_granted))
            else:
                new_origins = list(ep_origins)
            if "<all_urls>" in new_origins and "<all_urls>" not in new_perms:
                new_perms.append("<all_urls>")

            if new_perms != ep_perms or new_origins != ep_origins:
                ext_prefs_obj[gid] = {
                    "permissions": new_perms,
                    "origins": new_origins,
                    "data_collection": ep_dc,
                }
                did_touch_ext_prefs = True

            wid = f"{_gecko_make_widget_id(gid)}-browser-action"
            has_action = (not xpi_mf) or bool(xpi_mf.get("action") or xpi_mf.get("browser_action"))
            if src_pinned and src_enabled and has_action:
                if wid not in pin_widget_ids:
                    pin_widget_ids.append(wid)
            elif (not src_pinned) and conflict_policy == "overwrite" and already_installed:
                if wid not in unpin_widget_ids:
                    unpin_widget_ids.append(wid)

        # Migrate extension configuration
        src_eng = str(item.get("source_engine") or "")
        keys_written_this = 0
        idb_written_this = 0

        if src_eng == "gecko" and item.get("profile_dir") and item.get("gecko_uuid") and conflict_policy in ("overwrite", "newer"):
            src_pdir = Path(item["profile_dir"])
            src_uid = str(item["gecko_uuid"])
            for sfx in ("", "^userContextId=4294967295"):
                s_mdir = src_pdir / "storage" / "default" / f"moz-extension+++{src_uid}{sfx}"
                d_mdir = zen_prof.path / "storage" / "default" / f"moz-extension+++{uid}{sfx}"
                if not s_mdir.is_dir():
                    if conflict_policy == "overwrite" and not dry_run and d_mdir.exists():
                        shutil.rmtree(d_mdir)
                        did_touch_storage = True
                    continue
                if conflict_policy == "newer" and d_mdir.is_dir():
                    s_mt = _path_tree_max_mtime_us(s_mdir / "idb")
                    d_mt = _path_tree_max_mtime_us(d_mdir / "idb")
                    if d_mt > 0 and s_mt > 0 and s_mt < d_mt:
                        continue
                if dry_run:
                    keys_written_this += int(item.get("storage_local_count") or 0) if sfx else 0
                    idb_written_this += int(item.get("idb_item_count") or 0) if not sfx else 0
                    continue
                if d_mdir.exists():
                    shutil.rmtree(d_mdir)
                d_mdir.parent.mkdir(parents=True, exist_ok=True)
                shutil.copytree(s_mdir, d_mdir)
                full_orig = f"moz-extension://{uid}{sfx}"
                grp_s = f"{uid}{sfx}"
                (d_mdir / ".metadata-v2").write_bytes(
                    build_gecko_metadata_v2(timestamp_us=now_us, suffix=sfx, group=grp_s, full_origin=full_orig)
                )
                if src_uid != uid and (d_mdir / "idb").is_dir():
                    for sq_f in (d_mdir / "idb").glob("*.sqlite"):
                        c_fix = sqlite3.connect(str(sq_f), timeout=10.0)
                        try:
                            c_fix.execute("UPDATE database SET origin = ?", (full_orig,))
                            c_fix.commit()
                            try:
                                c_fix.execute("PRAGMA wal_checkpoint(TRUNCATE)")
                            except sqlite3.Error:
                                pass
                        finally:
                            c_fix.close()
                        for sfx_w in ("-wal", "-shm"):
                            Path(str(sq_f) + sfx_w).unlink(missing_ok=True)
                did_touch_storage = True
                if sfx:
                    keys_written_this += max(1, int(item.get("storage_local_count") or 0))
                else:
                    idb_written_this += int(item.get("idb_item_count") or 0)
            s_sync = _read_gecko_sync_map(src_pdir).get(str(item["source_id"])) or {}
            skip_sync_newer = False
            if conflict_policy == "newer" and (zen_prof.path / "storage-sync-v2.sqlite").is_file():
                s_sy_mt = _path_tree_max_mtime_us(src_pdir / "storage-sync-v2.sqlite", src_pdir / "storage-sync-v2.sqlite-wal")
                d_sy_mt = _path_tree_max_mtime_us(zen_prof.path / "storage-sync-v2.sqlite", zen_prof.path / "storage-sync-v2.sqlite-wal")
                if d_sy_mt > 0 and s_sy_mt > 0 and s_sy_mt < d_sy_mt:
                    skip_sync_newer = True
            if item.get("extra_sources"):
                ex_g = _collect_extra_sources_backfill_cfg(item, target_origin_pfx=f"moz-extension://{uid}/")
                if not dry_run and ex_g["storage_local"]:
                    bf_cnt = _write_gecko_webext_storage_local_sqlite(
                        zen_prof, uid, ex_g["storage_local"], conflict_policy="skip", now_us=now_us, idb_user_ver=idb_ver
                    )
                    if bf_cnt > 0:
                        keys_written_this += bf_cnt
                        did_touch_storage = True
                if ex_g["storage_sync"]:
                    s_sync = dict(s_sync)
                    for ek_s, ev_s in ex_g["storage_sync"].items():
                        s_sync.setdefault(ek_s, ev_s)
            if not skip_sync_newer:
                if s_sync:
                    sync_batch[gid] = _rewrite_ext_origin_refs(s_sync, f"moz-extension://{src_uid}/", f"moz-extension://{uid}/")
                elif conflict_policy == "overwrite" and already_installed and (zen_prof.path / "storage-sync-v2.sqlite").is_file():
                    sync_batch[gid] = {}
            migrated_Ids.append(gid)
        else:
            if "bundle_payload" in item:
                bp = item["bundle_payload"]
                b_exp_us = 0
                if isinstance(bundle_data, dict) and bundle_data.get("exported_at"):
                    try:
                        b_exp_us = max(0, int(dt.datetime.fromisoformat(str(bundle_data["exported_at"]).replace("Z", "+00:00")).timestamp() * 1_000_000))
                    except Exception:
                        b_exp_us = 0
                cfg = {
                    "storage_local": dict(bp.get("storage_local") or {}),
                    "storage_sync": dict(bp.get("storage_sync") or {}),
                    "stylus_styles": list(bp.get("stylus_styles") or []),
                    "config_mtime_us": int(bp.get("config_mtime_us") or b_exp_us or 0),
                }
                src_origin_pfx = bp.get("origin_prefix")
            elif src_eng == "chromium" and item.get("profile_dir"):
                cfg = read_chromium_extension_config(Path(item["profile_dir"]), str(item["source_id"]))
                src_origin_pfx = f"chrome-extension://{item['source_id']}/"
            elif src_eng == "gecko" and item.get("profile_dir"):
                cfg = read_gecko_extension_config(Path(item["profile_dir"]), str(item["source_id"]), item.get("gecko_uuid"))
                src_origin_pfx = f"moz-extension://{item['gecko_uuid']}/" if item.get("gecko_uuid") else None
            else:
                cfg = {"storage_local": {}, "storage_sync": {}, "stylus_styles": []}
                src_origin_pfx = None
            _merge_extra_sources_into_cfg(cfg, item, primary_origin_pfx=src_origin_pfx)

            dst_origin_pfx = f"moz-extension://{uid}/"
            src_is_gecko_cfg = bool(
                src_eng == "gecko"
                or (isinstance(src_origin_pfx, str) and src_origin_pfx.startswith("moz-extension://"))
            )
            s_loc = _sanitize_cross_browser_ext_storage_dict(
                _rewrite_ext_origin_refs(dict(cfg["storage_local"]), src_origin_pfx, dst_origin_pfx),
                src_is_gecko=src_is_gecko_cfg,
                dst_is_gecko=True,
                target_browser_id="gecko",
            )
            s_syn = _sanitize_cross_browser_ext_storage_dict(
                _rewrite_ext_origin_refs(dict(cfg["storage_sync"]), src_origin_pfx, dst_origin_pfx),
                src_is_gecko=src_is_gecko_cfg,
                dst_is_gecko=True,
                target_browser_id="gecko",
            )
            sty_list = _rewrite_ext_origin_refs(list(cfg.get("stylus_styles") or []), src_origin_pfx, dst_origin_pfx)
            bridged_sty = _bridge_stylus_styles_into_storage_local(s_loc, sty_list)
            non_stylus_idb_cnt = int(item.get("idb_item_count") or 0) if not sty_list and str(item.get("source_id") or "").lower() not in ("clngdbkpkpeebahjckkjfobafhncgmne", "{7a7a4a92-a2a0-41d1-9fd7-1e92480d612d}") else 0
            if non_stylus_idb_cnt > 0:
                stats.warnings.append(
                    f"拓展「{item.get('name')}」包含 {non_stylus_idb_cnt} 项私有 IndexedDB 数据（已完整迁移 storage.local/sync，跨内核或便携包模式不重写未知私有 IDB 表结构）。"
                )

            dst_sl_sq = zen_prof.path / "storage" / "default" / f"moz-extension+++{uid}^userContextId=4294967295" / "idb" / "3647222921wleabcEoxlt-eengsairo.sqlite"
            dst_ext_mt = _path_tree_max_mtime_us(dst_sl_sq, Path(str(dst_sl_sq) + "-wal"))
            src_ext_mt = int(cfg.get("config_mtime_us") or 0)
            skip_newer_g = bool(conflict_policy == "newer" and dst_ext_mt > 0 and src_ext_mt > 0 and src_ext_mt < dst_ext_mt)
            if skip_newer_g:
                pass
            elif dry_run:
                keys_written_this += len(s_loc) + len(s_syn)
                idb_written_this += bridged_sty
            else:
                if s_loc or (conflict_policy == "overwrite" and already_installed):
                    w_cnt = _write_gecko_webext_storage_local_sqlite(
                        zen_prof, uid, s_loc, conflict_policy=conflict_policy, now_us=now_us, idb_user_ver=idb_ver
                    )
                    keys_written_this += w_cnt
                    idb_written_this += bridged_sty
                    if s_loc:
                        did_touch_storage = True
                        if is_new_uid:
                            dyn_created_dirs.append(f"moz-extension+++{uid}^userContextId=4294967295")
                if s_syn:
                    sync_batch[gid] = s_syn
                elif conflict_policy == "overwrite" and already_installed and (zen_prof.path / "storage-sync-v2.sqlite").is_file():
                    sync_batch[gid] = {}
                migrated_Ids.append(gid)

        if not dry_run and is_new_uid:
            dyn_created_dirs.append(f"moz-extension+++{uid}")
            dyn_created_dirs.append(f"moz-extension+++{uid}^userContextId=4294967295")
        if not dry_run and (dyn_created_files or dyn_created_dirs):
            _record_dynamic_gecko_backup_creations(backup_dir, dyn_created_files, dyn_created_dirs)

        stats.ext_storage_keys_written += keys_written_this
        stats.ext_idb_items_written += idb_written_this
        results.append({
            "name": item["name"],
            "target_id": gid,
            "status": action_status,
            "enabled": src_enabled,
            "keys_written": keys_written_this,
            "idb_written": idb_written_this,
        })

    if not dry_run:
        for ex_addon in list(existing_addons_by_id.values()):
            if not isinstance(ex_addon, dict):
                continue
            ex_id = str(ex_addon.get("id") or "")
            if not _is_safe_gecko_addon_id(ex_id) or ex_addon.get("location") != "app-profile" or ex_addon.get("type") != "extension":
                continue
            if int(ex_addon.get("manifestVersion") or 2) < 3 or not bool(ex_addon.get("foreignInstall", True)):
                continue
            req_origs = {
                str(o).strip()
                for o in ((ex_addon.get("requestedPermissions") or {}).get("origins") or [])
                if isinstance(o, str) and _VALID_WEBEXT_ORIGIN_RE.match(str(o).strip())
            }
            ex_xpi = zen_prof.path / "extensions" / f"{ex_id}.xpi"
            if ex_xpi.is_file():
                ex_mf = _read_xpi_manifest_dict(ex_xpi)
                if int(ex_mf.get("manifest_version") or 2) >= 3:
                    req_origs.update(_extract_manifest_origin_patterns(ex_mf))
            if not req_origs:
                continue
            cur_ep = dict(ext_prefs_obj.get(ex_id) or {})
            cur_ep_perms = [str(x) for x in (cur_ep.get("permissions") or []) if isinstance(x, str)]
            cur_ep_origins = [str(x) for x in (cur_ep.get("origins") or []) if isinstance(x, str)]
            cur_ep_dc = [str(x) for x in (cur_ep.get("data_collection") or []) if isinstance(x, str)]
            healed_origins = sorted(req_origs) if not cur_ep_origins else list(cur_ep_origins)
            healed_perms = list(cur_ep_perms)
            if "<all_urls>" in healed_origins and "<all_urls>" not in healed_perms:
                healed_perms.append("<all_urls>")
            if healed_origins != cur_ep_origins or healed_perms != cur_ep_perms:
                ext_prefs_obj[ex_id] = {
                    "permissions": healed_perms,
                    "origins": healed_origins,
                    "data_collection": cur_ep_dc,
                }
                did_touch_ext_prefs = True

        if _repair_all_broken_gecko_ext_idb_schemas(zen_prof, fallback_user_ver=idb_ver) > 0:
            did_touch_storage = True

        if sync_batch:
            sync_existed_before = (zen_prof.path / "storage-sync-v2.sqlite").is_file()
            sync_w = _upsert_gecko_storage_sync(zen_prof, sync_batch, conflict_policy=conflict_policy)
            if not sync_existed_before and (zen_prof.path / "storage-sync-v2.sqlite").is_file():
                dyn_created_files.append("storage-sync-v2.sqlite")
            stats.ext_storage_keys_written += sync_w
        if ext_json_obj is not None and did_touch_xpis_or_state:
            tmp_ej = zen_prof.path / f".extensions.json.tmp-{os.getpid()}"
            tmp_ej.write_text(_json_dumps_utf8_safe(ext_json_obj), encoding="utf-8")
            os.replace(tmp_ej, ext_json_p)
        if did_touch_ext_prefs:
            tmp_ep = zen_prof.path / f".extension-preferences.json.tmp-{os.getpid()}"
            tmp_ep.write_text(_json_dumps_utf8_safe(ext_prefs_obj, indent=2), encoding="utf-8")
            if os.name != "nt":
                tmp_ep.chmod(0o600)
            if not ext_prefs_existed:
                dyn_created_files.append("extension-preferences.json")
                _record_dynamic_gecko_backup_creations(backup_dir, ["extension-preferences.json"], ())
            os.replace(tmp_ep, ext_prefs_p)

        # Update prefs.js atomically
        existing_lines = _update_gecko_ui_customization_prefs_lines(
            prefs_raw.splitlines(),
            pin_widget_ids=pin_widget_ids,
            unpin_widget_ids=unpin_widget_ids,
        )
        mig_pref_lits = {json.dumps(f"extensions.webextensions.ExtensionStorageIDB.migrated.{gid}", ensure_ascii=False) for gid in migrated_Ids}
        kept_lines: List[str] = []
        for ln in existing_lines:
            if 'user_pref("extensions.webextensions.uuids",' in ln:
                continue
            if did_touch_xpis_or_state and any(
                k in ln for k in ('"extensions.autoDisableScopes"', '"extensions.enabledScopes"', '"extensions.lastAppBuildId"', '"extensions.lastAppVersion"')
            ):
                continue
            if any(ml in ln for ml in mig_pref_lits):
                continue
            kept_lines.append(ln)
        if did_touch_xpis_or_state:
            kept_lines.append('user_pref("extensions.autoDisableScopes", 0);')
            kept_lines.append('user_pref("extensions.enabledScopes", 15);')
        kept_lines.append(f'user_pref("extensions.webextensions.uuids", {json.dumps(json.dumps(uuids_map, ensure_ascii=False))});')
        for gid in sorted(set(migrated_Ids)):
            pref_k_lit = json.dumps(f"extensions.webextensions.ExtensionStorageIDB.migrated.{gid}", ensure_ascii=False)
            kept_lines.append(f"user_pref({pref_k_lit}, true);")
        tmp_pf = zen_prof.path / f".prefs.js.tmp-{os.getpid()}"
        tmp_pf.write_text("\n".join(kept_lines) + "\n", encoding="utf-8")
        if os.name != "nt":
            tmp_pf.chmod(0o600)
        os.replace(tmp_pf, prefs_p)

        if did_touch_xpis_or_state or did_touch_ext_prefs:
            _invalidate_gecko_webext_startup_caches(zen_prof.path)
        if did_touch_storage:
            ext_touched_dirs = [
                f"moz-extension+++{u}"
                for u in uuids_map.values()
                if u and (zen_prof.path / "storage" / "default" / f"moz-extension+++{u}").is_dir()
            ]
            _sync_zen_storage_sqlite_origins(zen_prof, ext_touched_dirs, now_us=now_us)
        if dyn_created_files or dyn_created_dirs:
            _record_dynamic_gecko_backup_creations(backup_dir, dyn_created_files, dyn_created_dirs)

    return results


def _write_chromium_json_leveldb_dir(target_dir: Path, kv_dict: Dict[str, Any], *, conflict_policy: str) -> int:
    if not kv_dict:
        if conflict_policy == "overwrite" and target_dir.is_dir():
            shutil.rmtree(target_dir)
        return 0
    existing_raw = _read_all_leveldb_live_entries(target_dir) if target_dir.is_dir() else {}
    merged: Dict[bytes, bytes] = {}
    if conflict_policy == "skip" and existing_raw:
        merged.update(existing_raw)
        written = 0
        for k_s, v_obj in sorted(kv_dict.items()):
            kb = str(k_s).encode("utf-8")
            if kb in merged:
                continue
            merged[kb] = _json_dumps_utf8_safe(v_obj, separators=(",", ":")).encode("utf-8")
            written += 1
        if written == 0:
            return 0
    else:
        for k_s, v_obj in sorted(kv_dict.items()):
            merged[str(k_s).encode("utf-8")] = _json_dumps_utf8_safe(v_obj, separators=(",", ":")).encode("utf-8")
        written = len(merged)

    sorted_puts: List[Tuple[bytes, Optional[bytes]]] = [(k, v) for k, v in sorted(merged.items())]
    log_bytes, last_seq = build_leveldb_write_batches(sorted_puts, start_seq=1)
    man_bytes = build_leveldb_manifest_bytes("leveldb.BytewiseComparator", log_num=3, next_file_num=4, last_seq=last_seq)
    target_dir.parent.mkdir(parents=True, exist_ok=True)
    tmp_d = target_dir.parent / f".{target_dir.name}-tmp-{os.getpid()}"
    if tmp_d.exists():
        shutil.rmtree(tmp_d)
    tmp_d.mkdir(parents=True, exist_ok=True)
    (tmp_d / "MANIFEST-000001").write_bytes(man_bytes)
    (tmp_d / "000003.log").write_bytes(log_bytes)
    (tmp_d / "CURRENT").write_text("MANIFEST-000001\n", encoding="utf-8")
    (tmp_d / "LOCK").write_bytes(b"")
    if os.name != "nt":
        for fn in ("MANIFEST-000001", "000003.log", "CURRENT", "LOCK"):
            (tmp_d / fn).chmod(0o600)
    if target_dir.exists():
        shutil.rmtree(target_dir)
    os.replace(tmp_d, target_dir)
    return written


def _copy_leveldb_or_blob_tree_without_lock(src_dir: Path, dst_dir: Path) -> None:
    if not src_dir.is_dir():
        return
    dst_dir.parent.mkdir(parents=True, exist_ok=True)
    tmp_d = dst_dir.parent / f".{dst_dir.name}-cp-{os.getpid()}"
    if tmp_d.exists():
        shutil.rmtree(tmp_d)
    shutil.copytree(src_dir, tmp_d, ignore=shutil.ignore_patterns("LOCK"))
    if dst_dir.exists():
        shutil.rmtree(dst_dir)
    os.replace(tmp_d, dst_dir)


def _build_pending_chromium_extensions_guide_html(
    target_browser_name: str,
    pending_items: Sequence[Dict[str, Any]],
) -> str:
    active_rows = []
    disabled_rows = []
    for it in pending_items:
        cid = html_escape_attr(str(it["crx_id"]))
        nm = html_escape_attr(str(it["name"]))
        ver = html_escape_attr(str(it.get("version") or ""))
        cfg = html_escape_attr(str(it.get("config_summary") or "已预写入本地配置"))
        is_en = bool(it.get("enabled", True))
        cws_url = f"https://chromewebstore.google.com/detail/{cid}"
        btn_lbl = "一键打开商店安装" if is_en else "按需前往商店安装"
        row_h = (
            f'<div class="item"><div><strong>{nm}</strong> <span class="ver">v{ver}</span>'
            f'<div class="sub">{cfg} · ID: <code>{cid}</code></div></div>'
            f'<a class="btn{" btn-muted" if not is_en else ""}" href="{cws_url}" target="_blank" rel="noopener">{btn_lbl}</a></div>'
        )
        if is_en:
            active_rows.append(row_h)
        else:
            disabled_rows.append(row_h)
    sections_html = []
    if active_rows:
        sections_html.append(f'<div class="card">{chr(10).join(active_rows)}</div>')
    if disabled_rows:
        sections_html.append(
            '<h2>来源未开启拓展（已预写入配置 · 保持未激活）</h2>'
            '<p>以下拓展在来源浏览器处于未开启状态，已为你预写入全部本地配置且未触发自动挂载，需要时再点击安装即可自动加载原配置：</p>'
            f'<div class="card">{chr(10).join(disabled_rows)}</div>'
        )
    joined = "\n".join(sections_html)
    return f"""<!doctype html>
<html lang="zh-CN"><head><meta charset="utf-8"><title>待确认拓展安装引导 — {html_escape_attr(target_browser_name)}</title>
<style>
body{{font-family:-apple-system,BlinkMacSystemFont,"PingFang SC",sans-serif;background:#141413;color:#ECEAE4;max-width:780px;margin:36px auto;padding:0 20px;line-height:1.5}}
h1{{font-size:18px;margin:0 0 6px}}h2{{font-size:15px;margin:24px 0 6px}}p{{font-size:13px;color:#9C988E;margin:0 0 18px}}
.card{{background:#1D1D1B;border:1px solid #2E2E2B;border-radius:8px;overflow:hidden}}
.item{{display:flex;align-items:center;justify-content:space-between;gap:16px;padding:12px 16px;border-bottom:1px solid #262624}}
.item:last-child{{border-bottom:none}}.ver,.sub{{font-size:12px;color:#9C988E}}code{{font-family:ui-monospace,monospace}}
.btn{{background:#EDEDEA;color:#141413;text-decoration:none;font-size:12px;font-weight:600;padding:6px 12px;border-radius:5px;white-space:nowrap}}
.btn-muted{{background:#2C2C29;color:#D6D3CB;border:1px solid #3D3D39}}
</style></head><body>
<h1>{html_escape_attr(target_browser_name)} — 拓展本体一键启用 / 商店安装引导</h1>
<p>以下已启用拓展的全部本地配置、脚本与规则已预先写入到位。若浏览器已在右上角弹出「已添加新扩展程序」可直接点击启用；若目标浏览器（如 Helium）禁用了后台静默拉取，点击右侧按钮安装后配置将自动生效：</p>
{joined}</body></html>"""


def html_escape_attr(s: str) -> str:
    import html as _html_mod
    return _html_mod.escape(str(s or ""), quote=True)


def apply_extensions_to_chromium(
    src_ep: Optional[ResolvedEndpoint],
    target_profile: ArcProfileInfo,
    target_root: Path,
    target_spec: ChromiumBrowserSpec,
    stats: ProfileImportStats,
    *,
    source_profile_filters: Sequence[str] = (),
    bundle_data: Optional[Dict[str, Any]] = None,
    selected_extension_ids: Optional[Sequence[str]] = None,
    install_missing: bool = True,
    conflict_policy: str = "overwrite",
    now_us: int,
    dry_run: bool = False,
) -> Tuple[List[Dict[str, Any]], Optional[str]]:
    raw_items = _filter_selected_raw_extensions(
        _collect_source_extensions_raw(src_ep, source_profile_filters=source_profile_filters, bundle_data=bundle_data),
        selected_extension_ids,
    )
    if not raw_items:
        return [], None

    peer_idx = _get_local_peer_extension_index()
    existing_target_ids = {
        str(te["source_id"]).lower()
        for te in discover_chromium_profile_extensions(target_profile.profile_dir, target_profile.display_name)
    }
    ud = target_root / "User Data" if (target_root / "User Data").is_dir() else target_root
    update_url = (
        "https://edge.microsoft.com/extensionwebstorebase/v1/crx"
        if target_spec.browser_id == "edge"
        else "https://clients2.google.com/service/update2/crx"
    )

    ext_ls_batches: List[Tuple[str, Dict[str, str], int]] = []
    pending_store_items: List[Dict[str, Any]] = []
    pin_cids: List[str] = []
    unpin_cids: List[str] = []
    pref_state_updates: Dict[str, Tuple[bool, bool]] = {}
    results: List[Dict[str, Any]] = []

    sec_prefs_p = target_profile.profile_dir / "Secure Preferences"
    plain_prefs_p = target_profile.profile_dir / "Preferences"
    sec_has_ext_mac = False
    sec_has_settings_dict = False
    if sec_prefs_p.is_file():
        try:
            sd_obj = json.loads(sec_prefs_p.read_text(encoding="utf-8", errors="replace"))
            if isinstance(sd_obj, dict):
                sec_has_settings_dict = isinstance((sd_obj.get("extensions") or {}).get("settings"), dict)
                prot = sd_obj.get("protection") or {}
                macs = prot.get("macs") or {}
                ext_macs = (macs.get("extensions") or {}).get("settings")
                if ext_macs or prot.get("super_mac") or sd_obj.get("super_encrypted_hash"):
                    sec_has_ext_mac = True
        except Exception:
            sec_has_ext_mac = True

    for item in raw_items:
        cid, _, _, _ = _match_extension_to_target(item, "chromium", peer_idx)
        if not _is_valid_chromium_ext_id(cid):
            stats.extensions_skipped += 1
            results.append({"name": item["name"], "status": "skipped", "reason": "未匹配到对应的 32 位 Chromium 拓展 ID"})
            continue

        already_installed = cid in existing_target_ids
        if not already_installed and not install_missing:
            stats.extensions_skipped += 1
            results.append({"name": item["name"], "target_id": cid, "status": "skipped", "reason": "目标未安装（已关闭自动挂载）"})
            continue

        src_enabled = bool(item.get("enabled", True))
        src_incognito = bool(item.get("allow_incognito", False))
        src_pinned = bool(item.get("pinned", False))
        if src_pinned and src_enabled:
            if cid not in pin_cids:
                pin_cids.append(cid)
        elif (not src_pinned) and conflict_policy == "overwrite" and already_installed:
            if cid not in unpin_cids:
                unpin_cids.append(cid)
        if already_installed and conflict_policy != "skip":
            pref_state_updates[cid] = (src_enabled, src_incognito)

        src_eng = str(item.get("source_engine") or "")
        keys_w = 0
        idb_w = 0

        if src_eng == "chromium" and item.get("profile_dir") and conflict_policy in ("overwrite", "newer"):
            src_pdir = Path(item["profile_dir"])
            if dry_run:
                keys_w += int(item.get("storage_local_count") or 0) + int(item.get("storage_sync_count") or 0)
                idb_w += int(item.get("idb_item_count") or 0)
            else:
                s_les = src_pdir / "Local Extension Settings" / cid
                d_les = target_profile.profile_dir / "Local Extension Settings" / cid
                s_ses = src_pdir / "Sync Extension Settings" / cid
                d_ses = target_profile.profile_dir / "Sync Extension Settings" / cid
                s_mt_c = _path_tree_max_mtime_us(s_les, s_ses)
                d_mt_c = _path_tree_max_mtime_us(d_les, d_ses)
                if conflict_policy == "newer" and d_mt_c > 0 and s_mt_c > 0 and s_mt_c < d_mt_c:
                    pass
                elif s_les.is_dir():
                    _copy_leveldb_or_blob_tree_without_lock(s_les, d_les)
                    keys_w += int(item.get("storage_local_count") or 0)
                elif conflict_policy == "overwrite" and d_les.is_dir():
                    shutil.rmtree(d_les)
                if not (conflict_policy == "newer" and d_mt_c > 0 and s_mt_c > 0 and s_mt_c < d_mt_c) and s_ses.is_dir():
                    _copy_leveldb_or_blob_tree_without_lock(s_ses, d_ses)
                    keys_w += int(item.get("storage_sync_count") or 0)
                elif conflict_policy == "overwrite" and d_ses.is_dir():
                    shutil.rmtree(d_ses)
                if item.get("extra_sources") and not (conflict_policy == "newer" and d_mt_c > 0 and s_mt_c > 0 and s_mt_c < d_mt_c):
                    ex_c = _collect_extra_sources_backfill_cfg(item, target_origin_pfx=f"chrome-extension://{cid}/")
                    if ex_c["storage_local"]:
                        keys_w += _write_chromium_json_leveldb_dir(d_les, ex_c["storage_local"], conflict_policy="skip")
                    if ex_c["storage_sync"]:
                        keys_w += _write_chromium_json_leveldb_dir(d_ses, ex_c["storage_sync"], conflict_policy="skip")
                s_idb_mt = _path_tree_max_mtime_us(
                    src_pdir / "IndexedDB" / f"chrome-extension_{cid}_0.indexeddb.leveldb",
                    src_pdir / "IndexedDB" / f"chrome-extension_{cid}_0.indexeddb.blob",
                )
                d_idb_mt = _path_tree_max_mtime_us(
                    target_profile.profile_dir / "IndexedDB" / f"chrome-extension_{cid}_0.indexeddb.leveldb",
                    target_profile.profile_dir / "IndexedDB" / f"chrome-extension_{cid}_0.indexeddb.blob",
                )
                skip_idb_newer = bool(conflict_policy == "newer" and d_idb_mt > 0 and s_idb_mt > 0 and s_idb_mt < d_idb_mt)
                if not skip_idb_newer:
                    for idb_sfx in (".indexeddb.leveldb", ".indexeddb.blob"):
                        s_idb = src_pdir / "IndexedDB" / f"chrome-extension_{cid}_0{idb_sfx}"
                        d_idb = target_profile.profile_dir / "IndexedDB" / f"chrome-extension_{cid}_0{idb_sfx}"
                        if s_idb.is_dir():
                            _copy_leveldb_or_blob_tree_without_lock(s_idb, d_idb)
                        elif conflict_policy == "overwrite" and d_idb.is_dir():
                            shutil.rmtree(d_idb)
                    idb_w += int(item.get("idb_item_count") or 0)
        else:
            if "bundle_payload" in item:
                bp = item["bundle_payload"]
                b_exp_c_us = 0
                if isinstance(bundle_data, dict) and bundle_data.get("exported_at"):
                    try:
                        b_exp_c_us = max(0, int(dt.datetime.fromisoformat(str(bundle_data["exported_at"]).replace("Z", "+00:00")).timestamp() * 1_000_000))
                    except Exception:
                        b_exp_c_us = 0
                cfg = {
                    "storage_local": dict(bp.get("storage_local") or {}),
                    "storage_sync": dict(bp.get("storage_sync") or {}),
                    "ext_local_storage": dict(bp.get("ext_local_storage") or {}),
                    "stylus_styles": list(bp.get("stylus_styles") or []),
                    "config_mtime_us": int(bp.get("config_mtime_us") or b_exp_c_us or 0),
                }
                src_pfx = bp.get("origin_prefix")
            elif src_eng == "gecko" and item.get("profile_dir"):
                cfg = read_gecko_extension_config(Path(item["profile_dir"]), str(item["source_id"]), item.get("gecko_uuid"))
                src_pfx = f"moz-extension://{item['gecko_uuid']}/" if item.get("gecko_uuid") else None
            elif src_eng == "chromium" and item.get("profile_dir"):
                cfg = read_chromium_extension_config(Path(item["profile_dir"]), str(item["source_id"]))
                src_pfx = f"chrome-extension://{item['source_id']}/"
            else:
                cfg = {"storage_local": {}, "storage_sync": {}, "ext_local_storage": {}, "stylus_styles": []}
                src_pfx = None
            _merge_extra_sources_into_cfg(cfg, item, primary_origin_pfx=src_pfx)

            dst_pfx = f"chrome-extension://{cid}/"
            src_is_gecko_chr = bool(
                src_eng == "gecko"
                or (isinstance(src_pfx, str) and src_pfx.startswith("moz-extension://"))
            )
            s_loc = _sanitize_cross_browser_ext_storage_dict(
                _rewrite_ext_origin_refs(dict(cfg["storage_local"]), src_pfx, dst_pfx),
                src_is_gecko=src_is_gecko_chr,
                dst_is_gecko=False,
                target_browser_id=target_spec.browser_id,
            )
            s_syn = _sanitize_cross_browser_ext_storage_dict(
                _rewrite_ext_origin_refs(dict(cfg["storage_sync"]), src_pfx, dst_pfx),
                src_is_gecko=src_is_gecko_chr,
                dst_is_gecko=False,
                target_browser_id=target_spec.browser_id,
            )
            sty_l = _rewrite_ext_origin_refs(list(cfg.get("stylus_styles") or []), src_pfx, dst_pfx)
            bridged = _bridge_stylus_styles_into_storage_local(s_loc, sty_l)
            non_stylus_idb_c = int(item.get("idb_item_count") or 0) if not sty_l and str(item.get("source_id") or "").lower() not in ("clngdbkpkpeebahjckkjfobafhncgmne", "{7a7a4a92-a2a0-41d1-9fd7-1e92480d612d}") else 0
            if non_stylus_idb_c > 0:
                stats.warnings.append(
                    f"拓展「{item.get('name')}」包含 {non_stylus_idb_c} 项私有 IndexedDB 数据（已完整迁移 storage.local/sync，跨内核或便携包模式不重写未知私有 IDB 表结构）。"
                )

            dst_chr_mt = _path_tree_max_mtime_us(
                target_profile.profile_dir / "Local Extension Settings" / cid,
                target_profile.profile_dir / "Sync Extension Settings" / cid,
            )
            src_chr_mt = int(cfg.get("config_mtime_us") or 0)
            skip_newer_c = bool(conflict_policy == "newer" and dst_chr_mt > 0 and src_chr_mt > 0 and src_chr_mt < dst_chr_mt)
            if skip_newer_c:
                pass
            elif dry_run:
                keys_w += len(s_loc) + len(s_syn)
                idb_w += bridged
            else:
                if s_loc or (conflict_policy == "overwrite" and already_installed):
                    keys_w += _write_chromium_json_leveldb_dir(
                        target_profile.profile_dir / "Local Extension Settings" / cid,
                        s_loc,
                        conflict_policy=conflict_policy,
                    )
                    idb_w += bridged
                if s_syn or (conflict_policy == "overwrite" and already_installed):
                    keys_w += _write_chromium_json_leveldb_dir(
                        target_profile.profile_dir / "Sync Extension Settings" / cid,
                        s_syn,
                        conflict_policy=conflict_policy,
                    )
                if cfg.get("ext_local_storage"):
                    ext_ls_batches.append((f"chrome-extension://{cid}", dict(cfg["ext_local_storage"]), now_us))

        if already_installed:
            stats.extensions_updated += 1
            status_str = "updated"
        else:
            if not dry_run:
                if item.get("is_unpacked") and item.get("ext_dir") and Path(item["ext_dir"]).is_dir():
                    up_dst = ud / "Migrated Unpacked Extensions" / cid
                    if up_dst.exists():
                        shutil.rmtree(up_dst)
                    up_dst.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copytree(
                        Path(item["ext_dir"]),
                        up_dst,
                        symlinks=False,
                        ignore=lambda d_p, ns: [n_i for n_i in ns if (Path(d_p) / n_i).is_symlink()],
                    )
                else:
                    if src_enabled:
                        desc_json = json.dumps({"external_update_url": update_url}, indent=2)
                        for ext_root_d in ({ud / "External Extensions", target_root / "External Extensions"}):
                            ext_root_d.mkdir(parents=True, exist_ok=True)
                            jf = ext_root_d / f"{cid}.json"
                            jf.write_text(desc_json, encoding="utf-8")
                            if os.name != "nt":
                                jf.chmod(0o644)
                    pending_store_items.append({
                        "crx_id": cid,
                        "name": str(item["name"]),
                        "version": str(item["version"]),
                        "enabled": src_enabled,
                        "config_summary": f"已预写入 {keys_w} 项配置键" + (f" / {idb_w} 项样式" if idb_w else ""),
                    })
            stats.extensions_installed += 1
            status_str = "installed" if src_enabled else "staged_disabled"

        stats.ext_storage_keys_written += keys_w
        stats.ext_idb_items_written += idb_w
        results.append({
            "name": item["name"],
            "target_id": cid,
            "status": status_str,
            "enabled": src_enabled,
            "keys_written": keys_w,
            "idb_written": idb_w,
        })

    if not dry_run and pref_state_updates and sec_has_ext_mac:
        stats.warnings.append(
            f"目标 Chromium 配置启用了 Secure Preferences HMAC 保护，已安全保留现有启停/无痕校验签名（共 {len(pref_state_updates)} 个拓展配置数据已正常写入）。"
        )
    if not dry_run and (pin_cids or unpin_cids or (pref_state_updates and not sec_has_ext_mac)):
        if pin_cids or unpin_cids or (pref_state_updates and not sec_has_settings_dict and not sec_has_ext_mac):
            p_obj: Dict[str, Any] = {}
            if plain_prefs_p.is_file():
                try:
                    loaded_p = json.loads(plain_prefs_p.read_text(encoding="utf-8", errors="replace"))
                    if isinstance(loaded_p, dict):
                        p_obj = loaded_p
                except Exception:
                    p_obj = {}
            ext_p_obj = dict(p_obj.get("extensions") or {})
            did_change_plain = False
            if pin_cids or unpin_cids:
                cur_pins = [str(x).lower() for x in (ext_p_obj.get("pinned_extensions") or []) if isinstance(x, str)]
                new_pins = [x for x in cur_pins if x not in unpin_cids]
                for pc in pin_cids:
                    if pc not in new_pins:
                        new_pins.append(pc)
                if new_pins != cur_pins:
                    ext_p_obj["pinned_extensions"] = new_pins
                    did_change_plain = True
            if pref_state_updates and not sec_has_ext_mac and not sec_has_settings_dict:
                st_map = dict(ext_p_obj.get("settings") or {})
                for cid_u, (en_u, inc_u) in pref_state_updates.items():
                    if isinstance(st_map.get(cid_u), dict):
                        rec_u = dict(st_map[cid_u])
                        if en_u:
                            rec_u["state"] = 1
                            rec_u.pop("disable_reasons", None)
                        else:
                            rec_u["state"] = 0
                            rec_u["disable_reasons"] = [1]
                        if inc_u:
                            rec_u["incognito"] = True
                        elif conflict_policy == "overwrite" and "incognito" in rec_u:
                            rec_u["incognito"] = False
                        st_map[cid_u] = rec_u
                        did_change_plain = True
                ext_p_obj["settings"] = st_map
            if did_change_plain:
                p_obj["extensions"] = ext_p_obj
                plain_prefs_p.parent.mkdir(parents=True, exist_ok=True)
                tmp_pp = plain_prefs_p.parent / f".Preferences.tmp-{os.getpid()}"
                tmp_pp.write_text(_json_dumps_utf8_safe(p_obj), encoding="utf-8")
                if os.name != "nt":
                    tmp_pp.chmod(0o600)
                os.replace(tmp_pp, plain_prefs_p)

        if pref_state_updates and not sec_has_ext_mac and sec_has_settings_dict and sec_prefs_p.is_file():
            try:
                s_obj = json.loads(sec_prefs_p.read_text(encoding="utf-8", errors="replace"))
                if isinstance(s_obj, dict):
                    ext_s_obj = dict(s_obj.get("extensions") or {})
                    st_map = dict(ext_s_obj.get("settings") or {})
                    did_change_sec = False
                    for cid_u, (en_u, inc_u) in pref_state_updates.items():
                        if isinstance(st_map.get(cid_u), dict):
                            rec_u = dict(st_map[cid_u])
                            if en_u:
                                rec_u["state"] = 1
                                rec_u.pop("disable_reasons", None)
                            else:
                                rec_u["state"] = 0
                                rec_u["disable_reasons"] = [1]
                            if inc_u:
                                rec_u["incognito"] = True
                            elif conflict_policy == "overwrite" and "incognito" in rec_u:
                                rec_u["incognito"] = False
                            st_map[cid_u] = rec_u
                            did_change_sec = True
                    if did_change_sec:
                        ext_s_obj["settings"] = st_map
                        s_obj["extensions"] = ext_s_obj
                        tmp_sp = sec_prefs_p.parent / f".SecurePreferences.tmp-{os.getpid()}"
                        tmp_sp.write_text(_json_dumps_utf8_safe(s_obj), encoding="utf-8")
                        if os.name != "nt":
                            tmp_sp.chmod(0o600)
                        os.replace(tmp_sp, sec_prefs_p)
            except Exception:
                pass

    if not dry_run and ext_ls_batches:
        dummy_st = ProfileImportStats(target_profile.dir_name, target_profile.display_name, 0, target_profile.display_name)
        apply_local_storage_to_chromium(target_profile, [(ext_ls_batches, dummy_st)], conflict_policy=conflict_policy, now_us=now_us, dry_run=False)

    guide_path_str: Optional[str] = None
    if not dry_run and pending_store_items:
        guide_dir = ud / "Migrated Extensions"
        guide_dir.mkdir(parents=True, exist_ok=True)
        gp = guide_dir / "install_pending_extensions.html"
        gp.write_text(_build_pending_chromium_extensions_guide_html(target_spec.display_name, pending_store_items), encoding="utf-8")
        guide_path_str = str(gp)

    return results, guide_path_str


def export_extensions_for_bundle(
    src_ep: ResolvedEndpoint,
    *,
    source_profile_filters: Sequence[str] = (),
    selected_extension_ids: Optional[Sequence[str]] = None,
    strip_rebuildable_caches: bool = True,
) -> List[Dict[str, Any]]:
    raw_items = _filter_selected_raw_extensions(
        _collect_source_extensions_raw(src_ep, source_profile_filters=source_profile_filters),
        selected_extension_ids,
    )
    peer_idx = _get_local_peer_extension_index()
    exported: List[Dict[str, Any]] = []
    for item in raw_items:
        src_eng = str(item["source_engine"])
        sid = str(item["source_id"])
        pdir = Path(item["profile_dir"])
        if src_eng == "chromium":
            cfg = read_chromium_extension_config(pdir, sid, strip_rebuildable_caches=strip_rebuildable_caches)
            gid, slug, _, _ = _match_extension_to_target(item, "gecko", peer_idx)
            cid = sid
            orig_pfx = f"chrome-extension://{sid}/"
        else:
            cfg = read_gecko_extension_config(pdir, sid, item.get("gecko_uuid"), strip_rebuildable_caches=strip_rebuildable_caches)
            cid, slug, _, _ = _match_extension_to_target(item, "chromium", peer_idx)
            gid = sid
            orig_pfx = f"moz-extension://{item['gecko_uuid']}/" if item.get("gecko_uuid") else None
        _merge_extra_sources_into_cfg(cfg, item, primary_origin_pfx=orig_pfx, strip_rebuildable_caches=strip_rebuildable_caches)

        exported.append({
            "ext_key": sid,
            "source_engine": src_eng,
            "source_id": sid,
            "crx_id": cid,
            "gecko_id": gid,
            "amo_slug": slug,
            "origin_prefix": orig_pfx,
            "name": item["name"],
            "version": item["version"],
            "description": item["description"],
            "homepage_url": item["homepage_url"],
            "enabled": item["enabled"],
            "allow_incognito": bool(item.get("allow_incognito", False)),
            "pinned": bool(item.get("pinned", False)),
            "granted_origins": list(item.get("granted_origins") or []),
            "source_profiles": item.get("source_profiles") or [],
            "storage_local": cfg["storage_local"],
            "storage_sync": cfg["storage_sync"],
            "ext_local_storage": cfg["ext_local_storage"],
            "stylus_styles": cfg["stylus_styles"],
            "config_mtime_us": int(cfg.get("config_mtime_us") or 0),
        })
    return exported


def print_extensions_table(
    entries: Sequence[ExtensionCatalogEntry],
    *,
    source_name: str = "来源",
    target_name: str = "目标",
) -> None:
    cfg_cnt = sum(1 for e in entries if e.has_config)
    miss_cnt = sum(1 for e in entries if not e.target_installed)
    print("=" * 102)
    print(f"  {source_name} 拓展与配置目录 (共 {len(entries)} 个拓展 | 含本地配置: {cfg_cnt} 个 | {target_name} 未安装: {miss_cnt} 个)")
    print("=" * 102)
    print(f"  {'拓展名称':<28} {'版本':<10} {'本地配置':<16} {'目标状态':<16} {'迁移方案'}")
    print("-" * 102)
    for e in entries:
        nm = e.name[:26] + ".." if len(e.name) > 28 else e.name
        ver = e.version[:9]
        cfg_parts = []
        if e.storage_local_count:
            cfg_parts.append(f"{e.storage_local_count}L")
        if e.storage_sync_count:
            cfg_parts.append(f"{e.storage_sync_count}S")
        if e.idb_item_count:
            cfg_parts.append(f"{e.idb_item_count}IDB")
        cfg_s = "+".join(cfg_parts) if cfg_parts else "-"
        tgt_s = "已安装(启用)" if (e.target_installed and e.target_enabled) else ("已安装(禁用)" if e.target_installed else "未安装")
        print(f"  {nm:<28} {ver:<10} {cfg_s:<16} {tgt_s:<16} {e.install_label}")
    print("=" * 102 + "\n")


def export_sessions_to_bundle_dict(
    *,
    source_selector: Any = None,
    source_profile_filters: Sequence[str] = (),
    domain_filters: Sequence[str] = (),
    exclude_domain_filters: Sequence[str] = (),
    selected_base_domains: Optional[Sequence[str]] = None,
    only_auth_sites: bool = False,
    skip_tracker_domains: bool = False,
    include_cookies: bool = True,
    include_session: bool = True,
    include_local_storage: bool = True,
    include_extensions: bool = False,
    selected_extension_ids: Optional[Sequence[str]] = None,
    strip_waf_cookies: bool = True,
    auto_link_sso: bool = True,
    explicit_passphrase: Optional[str] = None,
) -> Dict[str, Any]:
    src_ep = resolve_any_endpoint(source_selector, for_source=True)
    if auto_link_sso and domain_filters:
        domain_filters = expand_domain_filters_with_sso(domain_filters)

    allowed_bds: Optional[Set[str]] = None
    if selected_base_domains is not None:
        allowed_bds = {strip_brackets_and_dots(d) for d in selected_base_domains if strip_brackets_and_dots(d)}
        if not allowed_bds:
            if include_extensions and (selected_extension_ids is None or len(selected_extension_ids) > 0):
                include_cookies = False
                include_local_storage = False
            else:
                raise MigrationError("未选择任何要导出的站点或拓展。", "empty_site_selection")

    if only_auth_sites or skip_tracker_domains:
        cat = scan_any_site_catalog(src_ep, source_profile_filters=source_profile_filters)
        qual = {s.base_domain for s in cat if (not only_auth_sites or s.has_auth_signal) and (not skip_tracker_domains or not s.is_tracker_domain)}
        allowed_bds = qual if allowed_bds is None else (allowed_bds & qual)

    if allowed_bds and auto_link_sso:
        extra: Set[str] = set()
        for bd in list(allowed_bds):
            extra.update(get_sso_companion_domains(bd)[0])
        allowed_bds.update(extra)

    now_us = int(time.time() * 1_000_000)
    low_pf = {str(x).strip().lower() for x in source_profile_filters if str(x).strip()}
    bundle_profiles: List[Dict[str, Any]] = []

    def _serialize_cookie(c: ConvertedCookie) -> Dict[str, Any]:
        return {
            "host": c.host,
            "base_domain": c.base_domain,
            "name": c.name,
            "value": c.value,
            "path": c.path,
            "expiry_ms": c.expiry_ms,
            "creation_us": c.creation_time_us,
            "last_accessed_us": c.last_accessed_us,
            "update_us": c.update_time_us,
            "is_secure": c.is_secure,
            "is_httponly": c.is_httponly,
            "same_site": -1 if c.same_site_modern == GECKO_SAMESITE_UNSET else c.same_site_modern,
            "scheme_map": c.scheme_map,
            "top_site": _decode_gecko_partition_key_to_top_site(c.origin_attributes),
            "user_context_id": _extract_user_context_id_from_oa(c.origin_attributes),
        }

    if src_ep.engine == "chromium":
        c_profs = src_ep.chromium_profiles
        if low_pf:
            c_profs = [p for p in c_profs if p.dir_name.lower() in low_pf or p.display_name.lower() in low_pf]
        ud = src_ep.root_path / "User Data" if (src_ep.root_path / "User Data").is_dir() else src_ep.root_path
        c_spec = src_ep.chromium_spec or infer_chromium_browser_spec(src_ep.root_path)
        pkc = c_spec.keychain_services[0] if c_spec.keychain_services else ("Chrome Safe Storage", "Chrome")
        with EphemeralArcKeyVault(ud, keychain_service=pkc[0], keychain_account=pkc[1], explicit_passphrase=explicit_passphrase, keychain_candidates=c_spec.keychain_services) as vault:
            for cp in c_profs:
                dummy_map = ProfileMapping(cp.dir_name, cp.display_name, list(cp.space_names), 0, "Default", "export")
                cks: List[ConvertedCookie] = []
                if include_cookies and cp.cookies_db_path.is_file():
                    cks, _ = read_and_convert_arc_profile_cookies(
                        cp, dummy_map, vault, now_us=now_us, domain_filters=domain_filters,
                        exclude_domain_filters=exclude_domain_filters, allowed_base_domains=allowed_bds,
                        include_session=include_session, strip_waf_cookies=strip_waf_cookies,
                    )
                ls_out: Dict[str, Dict[str, str]] = {}
                ls_ts_out: Dict[str, int] = {}
                fb_out: Dict[str, Dict[str, Dict[str, Any]]] = {}
                fb_ts_out: Dict[str, int] = {}
                if include_local_storage:
                    lsm, lsm_ts = read_arc_profile_local_storage(cp.profile_dir, use_cache=False)
                    for orig_u, kv in sorted(lsm.items()):
                        oh = (urllib.parse.urlsplit(orig_u).hostname or "").lower()
                        bd = compute_base_domain(oh)
                        if (allowed_bds is None or bd in allowed_bds) and domain_matches_filter(oh, domain_filters, exclude_domain_filters):
                            ls_out[orig_u] = normalize_telegram_web_local_storage(orig_u, kv)
                            ls_ts_out[orig_u] = int(lsm_ts.get(orig_u, 0))
                    fbm, fbm_ts = read_arc_profile_firebase_auth(cp.profile_dir, use_cache=False)
                    for orig_u, recs in sorted(fbm.items()):
                        oh = (urllib.parse.urlsplit(orig_u).hostname or "").lower()
                        bd = compute_base_domain(oh)
                        if (allowed_bds is None or bd in allowed_bds) and domain_matches_filter(oh, domain_filters, exclude_domain_filters):
                            fb_out[orig_u] = recs
                            fb_ts_out[orig_u] = int(fbm_ts.get(orig_u, 0))
                if cks or ls_out or fb_out:
                    bundle_profiles.append({
                        "id": cp.dir_name,
                        "label": cp.display_name,
                        "spaces": list(cp.space_names),
                        "cookies": [_serialize_cookie(c) for c in cks],
                        "local_storage": ls_out,
                        "local_storage_timestamps": ls_ts_out,
                        "firebase_idb": fb_out,
                        "firebase_idb_timestamps": fb_ts_out,
                    })
    else:
        g_profs = src_ep.gecko_profiles
        if low_pf:
            g_profs = [p for p in g_profs if p.name.lower() in low_pf or p.path.name.lower() in low_pf or str(p.path).lower() in low_pf]
        for gp in g_profs:
            cks = []
            if include_cookies:
                cks, _ = read_and_convert_gecko_profile_cookies(
                    gp, now_us=now_us, domain_filters=domain_filters,
                    exclude_domain_filters=exclude_domain_filters, allowed_base_domains=allowed_bds,
                    include_session=include_session, strip_waf_cookies=strip_waf_cookies,
                )
            ls_out = {}
            ls_ts_out = {}
            ls_by_cid_out: Dict[str, Dict[str, Dict[str, str]]] = {}
            ls_ts_by_cid_out: Dict[str, Dict[str, int]] = {}
            fb_out = {}
            fb_ts_out = {}
            fb_by_cid_out: Dict[str, Dict[str, Dict[str, Dict[str, Any]]]] = {}
            fb_ts_by_cid_out: Dict[str, Dict[str, int]] = {}
            if include_local_storage:
                ls_cid, ls_ts_cid = read_gecko_profile_local_storage(gp.path)
                for cid in sorted(k for k in ls_cid.keys() if k < 0x7FFFFFFF):
                    orig_m = ls_cid[cid]
                    c_map: Dict[str, Dict[str, str]] = {}
                    c_ts_map: Dict[str, int] = {}
                    for orig_u, kv in sorted(orig_m.items()):
                        oh = (urllib.parse.urlsplit(orig_u).hostname or "").lower()
                        bd = compute_base_domain(oh)
                        if (allowed_bds is None or bd in allowed_bds) and domain_matches_filter(oh, domain_filters, exclude_domain_filters):
                            norm_kv = normalize_telegram_web_local_storage(orig_u, kv)
                            t_val = int((ls_ts_cid.get(cid) or {}).get(orig_u, 0))
                            c_map[orig_u] = norm_kv
                            c_ts_map[orig_u] = t_val
                            if cid == 0 or (orig_u not in (ls_by_cid_out.get("0") or {}) and (orig_u not in ls_out or t_val > ls_ts_out.get(orig_u, -1))):
                                ls_out[orig_u] = norm_kv
                                ls_ts_out[orig_u] = t_val
                    if c_map:
                        ls_by_cid_out[str(cid)] = c_map
                        ls_ts_by_cid_out[str(cid)] = c_ts_map
                fb_cid, fb_ts_cid = read_gecko_profile_firebase_auth(gp.path)
                for cid in sorted(k for k in fb_cid.keys() if k < 0x7FFFFFFF):
                    orig_m = fb_cid[cid]
                    fc_map: Dict[str, Dict[str, Dict[str, Any]]] = {}
                    fc_ts_map: Dict[str, int] = {}
                    for orig_u, recs in sorted(orig_m.items()):
                        oh = (urllib.parse.urlsplit(orig_u).hostname or "").lower()
                        bd = compute_base_domain(oh)
                        if (allowed_bds is None or bd in allowed_bds) and domain_matches_filter(oh, domain_filters, exclude_domain_filters):
                            ft_val = int((fb_ts_cid.get(cid) or {}).get(orig_u, 0))
                            fc_map[orig_u] = recs
                            fc_ts_map[orig_u] = ft_val
                            if cid == 0 or (orig_u not in (fb_by_cid_out.get("0") or {}) and (orig_u not in fb_out or ft_val > fb_ts_out.get(orig_u, -1))):
                                fb_out[orig_u] = recs
                                fb_ts_out[orig_u] = ft_val
                    if fc_map:
                        fb_by_cid_out[str(cid)] = fc_map
                        fb_ts_by_cid_out[str(cid)] = fc_ts_map
            if cks or ls_out or fb_out or ls_by_cid_out or fb_by_cid_out:
                g_entry: Dict[str, Any] = {
                    "id": gp.name,
                    "label": gp.name,
                    "spaces": [w.name for w in gp.workspaces if w.name],
                    "cookies": [_serialize_cookie(c) for c in cks],
                    "local_storage": ls_out,
                    "local_storage_timestamps": ls_ts_out,
                    "firebase_idb": fb_out,
                    "firebase_idb_timestamps": fb_ts_out,
                }
                if ls_by_cid_out:
                    g_entry["local_storage_by_container"] = ls_by_cid_out
                    g_entry["local_storage_ts_by_container"] = ls_ts_by_cid_out
                if fb_by_cid_out:
                    g_entry["firebase_idb_by_container"] = fb_by_cid_out
                    g_entry["firebase_idb_ts_by_container"] = fb_ts_by_cid_out
                if gp.containers:
                    g_entry["containers"] = [
                        {"user_context_id": ci.user_context_id, "name": ci.name, "icon": ci.icon, "color": ci.color}
                        for ci in gp.containers
                        if ci.user_context_id < 0x7FFFFFFF
                    ]
                bundle_profiles.append(g_entry)

    exported_exts = (
        export_extensions_for_bundle(
            src_ep,
            source_profile_filters=source_profile_filters,
            selected_extension_ids=selected_extension_ids,
        )
        if include_extensions
        else []
    )
    out_bundle: Dict[str, Any] = {
        "format": "browser-sessions-bundle",
        "version": 1,
        "tool_version": TOOL_VERSION,
        "exported_at": dt.datetime.now(dt.timezone.utc).isoformat(),
        "source": {"engine": src_ep.engine, "browser_id": src_ep.browser_id, "browser_name": src_ep.display_name},
        "profiles": bundle_profiles,
    }
    if exported_exts:
        out_bundle["extensions"] = exported_exts
    return out_bundle


def filter_bundle_dict_for_export(
    bundle_dict: Dict[str, Any],
    *,
    source_profile_filters: Sequence[str] = (),
    selected_base_domains: Optional[Sequence[str]] = None,
    include_cookies: bool = True,
    include_session: bool = True,
    include_local_storage: bool = True,
    include_extensions: bool = False,
    selected_extension_ids: Optional[Sequence[str]] = None,
    strip_waf_cookies: bool = True,
    auto_link_sso: bool = True,
) -> Dict[str, Any]:
    low_pf = {str(x).strip().lower() for x in source_profile_filters if str(x).strip()}
    allowed_bds: Optional[Set[str]] = None
    if selected_base_domains is not None:
        allowed_bds = {strip_brackets_and_dots(d) for d in selected_base_domains if strip_brackets_and_dots(d)}
        if allowed_bds and auto_link_sso:
            extra_sso: Set[str] = set()
            for bd_i in list(allowed_bds):
                extra_sso.update(get_sso_companion_domains(bd_i)[0])
            allowed_bds.update(extra_sso)

    now_ms = int(time.time() * 1000)
    filtered_profiles: List[Dict[str, Any]] = []
    for prof in (bundle_dict.get("profiles") or []):
        if not isinstance(prof, dict):
            continue
        pid = str(prof.get("id") or "Default")
        plabel = str(prof.get("label") or pid)
        if low_pf and pid.lower() not in low_pf and plabel.lower() not in low_pf:
            continue
        out_cks: List[Dict[str, Any]] = []
        if include_cookies and (allowed_bds is None or len(allowed_bds) > 0):
            for ck in (prof.get("cookies") or []):
                if not isinstance(ck, dict):
                    continue
                host_s = str(ck.get("host") or "").strip().lower()
                name_s = str(ck.get("name") or "")
                bd = compute_base_domain(host_s)
                if not bd or (allowed_bds is not None and bd not in allowed_bds):
                    continue
                if strip_waf_cookies and is_transient_waf_cookie(name_s):
                    continue
                exp_ms = int(ck.get("expiry_ms") or 0)
                if exp_ms <= 0 and not include_session:
                    continue
                if exp_ms > 0 and exp_ms <= now_ms:
                    continue
                out_cks.append(dict(ck))

        def _filter_origin_dict(orig_map: Any) -> Dict[str, Any]:
            if not include_local_storage or not isinstance(orig_map, dict):
                return {}
            if allowed_bds is not None and len(allowed_bds) == 0:
                return {}
            kept: Dict[str, Any] = {}
            for ou, payload in orig_map.items():
                oh = (urllib.parse.urlsplit(str(ou)).hostname or "").lower()
                bd = compute_base_domain(oh)
                if not bd:
                    continue
                if allowed_bds is None or bd in allowed_bds:
                    kept[str(ou)] = payload
            return kept

        out_ls = _filter_origin_dict(prof.get("local_storage"))
        out_fb = _filter_origin_dict(prof.get("firebase_idb"))
        raw_ls_ts = prof.get("local_storage_timestamps") or {}
        raw_fb_ts = prof.get("firebase_idb_timestamps") or {}
        out_ls_ts = {k: int(raw_ls_ts[k]) for k in out_ls if k in raw_ls_ts}
        out_fb_ts = {k: int(raw_fb_ts[k]) for k in out_fb if k in raw_fb_ts}

        out_ls_by_c: Dict[str, Any] = {}
        out_ls_ts_by_c: Dict[str, Any] = {}
        if include_local_storage and isinstance(prof.get("local_storage_by_container"), dict):
            raw_ct = prof.get("local_storage_ts_by_container") or {}
            for cid_k, cm in prof["local_storage_by_container"].items():
                km = _filter_origin_dict(cm)
                if km:
                    out_ls_by_c[str(cid_k)] = km
                    cts = raw_ct.get(cid_k) or raw_ct.get(str(cid_k)) or {}
                    out_ls_ts_by_c[str(cid_k)] = {k: int(cts[k]) for k in km if k in cts}

        out_fb_by_c: Dict[str, Any] = {}
        out_fb_ts_by_c: Dict[str, Any] = {}
        if include_local_storage and isinstance(prof.get("firebase_idb_by_container"), dict):
            raw_fct = prof.get("firebase_idb_ts_by_container") or {}
            for cid_k, cm in prof["firebase_idb_by_container"].items():
                km = _filter_origin_dict(cm)
                if km:
                    out_fb_by_c[str(cid_k)] = km
                    fcts = raw_fct.get(cid_k) or raw_fct.get(str(cid_k)) or {}
                    out_fb_ts_by_c[str(cid_k)] = {k: int(fcts[k]) for k in km if k in fcts}

        if out_cks or out_ls or out_fb or out_ls_by_c or out_fb_by_c:
            np_entry: Dict[str, Any] = {
                "id": pid,
                "label": plabel,
                "spaces": list(prof.get("spaces") or []),
                "cookies": out_cks,
                "local_storage": out_ls,
                "firebase_idb": out_fb,
            }
            if out_ls_ts:
                np_entry["local_storage_timestamps"] = out_ls_ts
            if out_fb_ts:
                np_entry["firebase_idb_timestamps"] = out_fb_ts
            if out_ls_by_c:
                np_entry["local_storage_by_container"] = out_ls_by_c
                np_entry["local_storage_ts_by_container"] = out_ls_ts_by_c
            if out_fb_by_c:
                np_entry["firebase_idb_by_container"] = out_fb_by_c
                np_entry["firebase_idb_ts_by_container"] = out_fb_ts_by_c
            if prof.get("containers"):
                np_entry["containers"] = list(prof["containers"])
            filtered_profiles.append(np_entry)

    out_b: Dict[str, Any] = {
        "format": "browser-sessions-bundle",
        "version": int(bundle_dict.get("version") or 1),
        "tool_version": TOOL_VERSION,
        "exported_at": dt.datetime.now(dt.timezone.utc).isoformat(),
        "source": dict(bundle_dict.get("source") or {"engine": "bundle", "browser_id": "bundle", "browser_name": "Bundle"}),
        "profiles": filtered_profiles,
    }
    if include_extensions and isinstance(bundle_dict.get("extensions"), list):
        sel_ext_low = (
            {str(x).strip().lower() for x in selected_extension_ids if str(x).strip()}
            if selected_extension_ids is not None
            else None
        )
        kept_exts: List[Dict[str, Any]] = []
        for b_ext in bundle_dict["extensions"]:
            if not isinstance(b_ext, dict):
                continue
            e_profs = [str(x) for x in (b_ext.get("source_profiles") or ["Default"])]
            if low_pf and not any(p.lower() in low_pf for p in e_profs):
                continue
            if sel_ext_low is not None:
                cand_keys = {
                    str(b_ext.get(k) or "").strip().lower()
                    for k in ("ext_key", "source_id", "crx_id", "gecko_id", "amo_slug", "name")
                    if b_ext.get(k)
                }
                nm_low = str(b_ext.get("name") or "").strip().lower()
                if not (cand_keys & sel_ext_low) and not any(w in nm_low for w in sel_ext_low if len(w) >= 4):
                    continue
            kept_exts.append(dict(b_ext))
        if kept_exts:
            out_b["extensions"] = kept_exts
    return out_b


def write_session_bundle_file(output_path: Path, bundle_dict: Dict[str, Any], passphrase: Optional[str] = None) -> Path:
    raw = serialize_session_bundle_bytes(bundle_dict, passphrase=passphrase)
    out = output_path.expanduser().resolve()
    out.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_s = tempfile.mkstemp(prefix=".bundle-", dir=str(out.parent))
    tmp_p = Path(tmp_s)
    try:
        if hasattr(os, "fchmod"):
            os.fchmod(fd, 0o600)
        with os.fdopen(fd, "wb") as f:
            f.write(raw)
            f.flush()
            os.fsync(f.fileno())
        os.replace(tmp_p, out)
    except Exception:
        tmp_p.unlink(missing_ok=True)
        raise
    return out


def rollback_any_target_with_status(
    target_selector: Any = None,
    *,
    target_profile_selector: Optional[str] = None,
    backup_dir: Optional[Path] = None,
    quit_target: bool = False,
    relaunch_target: bool = True,
    target_launch_hint: Optional[str] = None,
    target_reopen_url: Optional[str] = None,
) -> Tuple[Path, bool]:
    tgt_ep = resolve_any_endpoint(target_selector, prefer_engine="gecko")
    did_relaunch = False
    if tgt_ep.engine == "gecko":
        zp = select_zen_profile(tgt_ep.gecko_profiles, target_profile_selector)
        g_spec = tgt_ep.gecko_spec or infer_gecko_browser_spec(zp.path)
        was_running = is_zen_running(zp.path)
        in_known_g = _is_path_under_known_browser_roots("gecko", g_spec.browser_id, zp.path)
        captured_hint = (_capture_running_gecko_launch_hint(g_spec) if (was_running and in_known_g) else None) or target_launch_hint
        try:
            restored = rollback_zen_backup(
                zp,
                backup_dir=backup_dir,
                quit_zen=quit_target,
                relaunch_zen=False,
                launch_hint=captured_hint,
            )
        finally:
            if was_running and quit_target and relaunch_target and not is_zen_running(zp.path):
                did_relaunch = relaunch_gecko_browser(g_spec, zp.path, launch_hint=captured_hint, reopen_url=target_reopen_url)
        return restored, did_relaunch

    cp = select_chromium_profile(tgt_ep.chromium_profiles, target_profile_selector)
    c_spec = tgt_ep.chromium_spec or infer_chromium_browser_spec(tgt_ep.root_path)
    was_running = is_chromium_running(tgt_ep.root_path, c_spec)
    in_known_c = c_spec.browser_id != "custom" and _is_path_under_known_browser_roots("chromium", c_spec.browser_id, tgt_ep.root_path)
    captured_hint = (_capture_running_chromium_launch_hint(c_spec) if (was_running and in_known_c) else None) or target_launch_hint
    try:
        restored = rollback_chromium_backup(
            cp.profile_dir,
            spec=c_spec,
            backup_dir=backup_dir,
            quit_target=quit_target,
            relaunch_target=False,
            launch_hint=captured_hint,
        )
    finally:
        if was_running and quit_target and relaunch_target and not is_chromium_running(tgt_ep.root_path, c_spec):
            did_relaunch = relaunch_chromium_browser(c_spec, tgt_ep.root_path, launch_hint=captured_hint, reopen_url=target_reopen_url)
    return restored, did_relaunch


def rollback_any_target(
    target_selector: Any = None,
    *,
    target_profile_selector: Optional[str] = None,
    backup_dir: Optional[Path] = None,
    quit_target: bool = False,
    relaunch_target: bool = True,
    target_launch_hint: Optional[str] = None,
) -> Path:
    return rollback_any_target_with_status(
        target_selector,
        target_profile_selector=target_profile_selector,
        backup_dir=backup_dir,
        quit_target=quit_target,
        relaunch_target=relaunch_target,
        target_launch_hint=target_launch_hint,
    )[0]


def open_any_target_browser(
    target_selector: Any = None,
    *,
    target_profile_selector: Optional[str] = None,
    launch_hint: Optional[str] = None,
) -> Tuple[str, bool]:
    tgt_ep = resolve_any_endpoint(target_selector, prefer_engine="gecko")
    if tgt_ep.engine == "gecko":
        zp = select_zen_profile(tgt_ep.gecko_profiles, target_profile_selector)
        if is_zen_running(zp.path):
            return tgt_ep.display_name, True
        g_spec = tgt_ep.gecko_spec or infer_gecko_browser_spec(zp.path)
        ok = relaunch_gecko_browser(g_spec, zp.path, launch_hint=launch_hint, allow_custom_path_fallback=bool(launch_hint))
        return tgt_ep.display_name, ok
    select_chromium_profile(tgt_ep.chromium_profiles, target_profile_selector)
    c_spec = tgt_ep.chromium_spec or infer_chromium_browser_spec(tgt_ep.root_path)
    if is_chromium_running(tgt_ep.root_path, c_spec):
        return tgt_ep.display_name, True
    ok = relaunch_chromium_browser(c_spec, tgt_ep.root_path, launch_hint=launch_hint, allow_custom_path_fallback=bool(launch_hint))
    return tgt_ep.display_name, ok


def run_universal_session_migration(
    *,
    source_selector: Any = None,
    target_selector: Any = None,
    target_profile_selector: Optional[str] = None,
    source_profile_filters: Sequence[str] = (),
    bundle_data: Optional[Dict[str, Any]] = None,
    domain_filters: Sequence[str] = (),
    exclude_domain_filters: Sequence[str] = (),
    selected_base_domains: Optional[Sequence[str]] = None,
    only_auth_sites: bool = False,
    skip_tracker_domains: bool = False,
    container_map: Optional[Dict[str, int]] = None,
    single_container: Optional[int] = None,
    auto_create_containers: bool = True,
    conflict_policy: str = "overwrite",
    include_cookies: bool = True,
    include_session: bool = False,
    include_local_storage: bool = True,
    include_extensions: bool = False,
    selected_extension_ids: Optional[Sequence[str]] = None,
    install_missing_extensions: bool = True,
    strip_waf_cookies: bool = True,
    auto_link_sso: bool = True,
    session_ttl_hours: float = 24.0,
    partitioned_mode: str = "convert",
    dry_run: bool = False,
    quit_target: bool = False,
    relaunch_target: bool = True,
    open_target_after: bool = False,
    target_launch_hint: Optional[str] = None,
    target_reopen_url: Optional[str] = None,
    explicit_passphrase: Optional[str] = None,
    target_explicit_passphrase: Optional[str] = None,
) -> ImportRunReport:
    """Universal 4-Way Session Migrator: (Chromium | Gecko | Bundle) -> (Chromium | Gecko)."""
    if bundle_data is not None:
        src_ep = None
        tgt_ep = resolve_any_endpoint(target_selector, prefer_engine=("gecko" if not target_selector else None))
    elif source_selector and not target_selector:
        src_ep = resolve_any_endpoint(source_selector, for_source=True)
        tgt_ep = resolve_any_endpoint(
            None,
            prefer_engine=("gecko" if src_ep.engine == "chromium" else None),
            exclude_id=src_ep.browser_id,
        )
    elif target_selector and not source_selector:
        tgt_ep = resolve_any_endpoint(target_selector)
        src_ep = resolve_any_endpoint(None, exclude_id=tgt_ep.browser_id, for_source=True)
    elif source_selector and target_selector:
        src_ep = resolve_any_endpoint(source_selector, for_source=True)
        tgt_ep = resolve_any_endpoint(target_selector)
    else:
        src_ep = resolve_any_endpoint(None, for_source=True)
        tgt_ep = resolve_any_endpoint(
            None,
            prefer_engine=("gecko" if src_ep.engine == "chromium" else None),
            exclude_id=src_ep.browser_id,
        )

    if (
        bundle_data is None
        and src_ep is not None
        and (not source_selector or not target_selector)
        and src_ep.browser_id == tgt_ep.browser_id
    ):
        raise MigrationError("来源浏览器与目标浏览器不能相同。", "same_browser")

    if bundle_data is None and src_ep is not None and src_ep.engine == "chromium" and tgt_ep.engine == "gecko":
        return _run_chromium_to_gecko_migration(
            arc_path=(str(source_selector) if source_selector else src_ep.browser_id),
            zen_path=(str(target_selector) if target_selector else tgt_ep.browser_id),
            zen_profile_selector=target_profile_selector,
            arc_profile_filters=source_profile_filters,
            domain_filters=domain_filters,
            exclude_domain_filters=exclude_domain_filters,
            selected_base_domains=selected_base_domains,
            only_auth_sites=only_auth_sites,
            skip_tracker_domains=skip_tracker_domains,
            container_map=container_map,
            single_container=single_container,
            auto_create_containers=auto_create_containers,
            conflict_policy=conflict_policy,
            include_cookies=include_cookies,
            include_session=include_session,
            include_local_storage=include_local_storage,
            include_extensions=include_extensions,
            selected_extension_ids=selected_extension_ids,
            install_missing_extensions=install_missing_extensions,
            strip_waf_cookies=strip_waf_cookies,
            auto_link_sso=auto_link_sso,
            session_ttl_hours=session_ttl_hours,
            partitioned_mode=partitioned_mode,
            dry_run=dry_run,
            quit_zen=quit_target,
            relaunch_target=relaunch_target,
            open_target_after=open_target_after,
            target_launch_hint=target_launch_hint,
            target_reopen_url=target_reopen_url,
            explicit_passphrase=explicit_passphrase,
        )

    if not include_cookies and not include_local_storage and not include_extensions:
        raise MigrationError("不能同时关闭 Cookie、Local Storage 与拓展迁移。", "bad_args")

    if auto_link_sso and domain_filters:
        domain_filters = expand_domain_filters_with_sso(domain_filters)

    allowed_bds: Optional[Set[str]] = None
    if selected_base_domains is not None:
        allowed_bds = {strip_brackets_and_dots(d) for d in selected_base_domains if strip_brackets_and_dots(d)}
        if not allowed_bds:
            if include_extensions and (selected_extension_ids is None or len(selected_extension_ids) > 0):
                include_cookies = False
                include_local_storage = False
            else:
                raise MigrationError("未勾选任何要导入的站点或拓展（请至少勾选 1 项）。", "empty_site_selection")

    if only_auth_sites or skip_tracker_domains:
        cat = scan_any_site_catalog(src_ep, source_profile_filters=source_profile_filters, target_ep=tgt_ep, target_profile_selector=target_profile_selector, bundle_data=bundle_data)
        qual = {s.base_domain for s in cat if (not only_auth_sites or s.has_auth_signal) and (not skip_tracker_domains or not s.is_tracker_domain)}
        allowed_bds = qual if allowed_bds is None else (allowed_bds & qual)

    if allowed_bds and auto_link_sso:
        extra_s: Set[str] = set()
        for bd in list(allowed_bds):
            extra_s.update(get_sso_companion_domains(bd)[0])
        allowed_bds.update(extra_s)
    if allowed_bds is not None and exclude_domain_filters:
        allowed_bds = {bd for bd in allowed_bds if domain_matches_filter(bd, (), exclude_domain_filters)}

    now_us = int(time.time() * 1_000_000)
    now_ms = now_us // 1000
    low_pf = {str(x).strip().lower() for x in source_profile_filters if str(x).strip()}

    src_units: List[Tuple[str, str, Optional[Path], List[ConvertedCookie], ProfileImportStats, Dict[str, Dict[str, str]], Dict[str, int], Dict[str, Dict[str, Dict[str, Any]]], Dict[str, int]]] = []
    src_unit_cid_ls: List[Tuple[Dict[int, Dict[str, Dict[str, str]]], Dict[int, Dict[str, int]]]] = []
    src_unit_cid_fb: List[Tuple[Dict[int, Dict[str, Dict[str, Dict[str, Any]]]], Dict[int, Dict[str, int]]]] = []
    src_container_names: Dict[int, str] = {}

    eff_source_engine: Optional[str] = None
    if bundle_data is not None:
        b_eng_raw = str((bundle_data.get("source") or {}).get("engine") or "").strip().lower()
        if b_eng_raw in ("chromium", "gecko"):
            eff_source_engine = b_eng_raw
    elif src_ep is not None:
        eff_source_engine = src_ep.engine
    is_cross_engine_mig = bool(eff_source_engine and eff_source_engine != tgt_ep.engine)

    if bundle_data is not None:
        bundle_default_ts_us = 0
        raw_exp_at = str(bundle_data.get("exported_at") or "").strip()
        if raw_exp_at:
            try:
                exp_dt = dt.datetime.fromisoformat(raw_exp_at.replace("Z", "+00:00"))
                bundle_default_ts_us = max(0, int(exp_dt.timestamp() * 1_000_000))
            except Exception:
                bundle_default_ts_us = 0
        for prof in bundle_data.get("profiles", []):
            pid = str(prof.get("id") or "Default")
            plabel = str(prof.get("label") or pid)
            if low_pf and pid.lower() not in low_pf and plabel.lower() not in low_pf:
                continue
            for c_meta in (prof.get("containers") or []):
                if isinstance(c_meta, dict):
                    try:
                        cm_id = int(c_meta.get("user_context_id") or 0)
                        if 0 < cm_id < 0x7FFFFFFF and c_meta.get("name"):
                            src_container_names.setdefault(cm_id, str(c_meta["name"]))
                    except (TypeError, ValueError):
                        pass
            st = ProfileImportStats(arc_profile=pid, arc_display_name=plabel, user_context_id=0, container_name="Default")
            cks: List[ConvertedCookie] = []
            raw_cks = prof.get("cookies") or []
            st.read_total = len(raw_cks)
            if include_cookies:
                for ck in raw_cks:
                    host_s = str(ck.get("host") or "").strip().lower()
                    name_s = str(ck.get("name") or "")
                    val_s = str(ck.get("value") or "")
                    path_s = str(ck.get("path") or "/")
                    bd = compute_base_domain(host_s)
                    if not bd or (allowed_bds is not None and bd not in allowed_bds) or not domain_matches_filter(host_s, domain_filters, exclude_domain_filters):
                        st.skipped_domain_filter += 1
                        continue
                    if (strip_waf_cookies and is_transient_waf_cookie(name_s)) or (
                        is_cross_engine_mig and is_cross_engine_bound_cookie(host_s, name_s)
                    ):
                        st.skipped_waf += 1
                        continue
                    exp_ms = int(ck.get("expiry_ms") or 0)
                    if exp_ms <= 0:
                        if not include_session:
                            st.skipped_session += 1
                            continue
                        exp_ms = now_ms + int(session_ttl_hours * 3600 * 1000)
                    elif exp_ms <= now_ms:
                        st.skipped_expired += 1
                        continue
                    top_s = str(ck.get("top_site") or "")
                    enc_pk: Optional[str] = None
                    if top_s:
                        if partitioned_mode == "skip":
                            st.skipped_partitioned += 1
                            continue
                        enc_pk = format_gecko_partition_key(top_s)
                        if enc_pk is None:
                            st.skipped_partitioned += 1
                            continue
                    is_sec_i = 1 if int(ck.get("is_secure") or 0) else 0
                    if not validate_cookie_record(host_s, name_s, val_s, path_s, is_sec_i):
                        st.skipped_invalid += 1
                        continue
                    ss_in = int(ck.get("same_site") if ck.get("same_site") is not None else -1)
                    if ss_in < 0 or (ss_in == 0 and not is_sec_i):
                        ss_mod = GECKO_SAMESITE_UNSET
                        ss_leg = 1
                        ss_raw = 0
                    else:
                        ss_mod = ss_in
                        ss_leg = ss_in
                        ss_raw = ss_in
                    cks.append(ConvertedCookie(
                        origin_attributes=build_origin_attributes(int(ck.get("user_context_id") or 0), enc_pk),
                        name=name_s, value=val_s, host=host_s, base_domain=bd, path=path_s,
                        expiry_sec=exp_ms // 1000, expiry_ms=exp_ms,
                        last_accessed_us=int(ck.get("last_accessed_us") or now_us),
                        creation_time_us=int(ck.get("creation_us") or now_us),
                        update_time_us=int(ck.get("update_us") or now_us),
                        is_secure=is_sec_i, is_httponly=int(ck.get("is_httponly") or 0),
                        same_site_modern=ss_mod, same_site_legacy=ss_leg,
                        raw_same_site=ss_raw, scheme_map=int(ck.get("scheme_map") or 2),
                        is_partitioned=(1 if enc_pk else 0), source_profile=pid,
                    ))
            ls_m: Dict[str, Dict[str, str]] = {}
            ls_t: Dict[str, int] = {}
            fb_m: Dict[str, Dict[str, Dict[str, Any]]] = {}
            fb_t: Dict[str, int] = {}
            b_ls_by_cid: Dict[int, Dict[str, Dict[str, str]]] = {}
            b_ls_ts_by_cid: Dict[int, Dict[str, int]] = {}
            b_fb_by_cid: Dict[int, Dict[str, Dict[str, Dict[str, Any]]]] = {}
            b_fb_ts_by_cid: Dict[int, Dict[str, int]] = {}
            if include_local_storage:
                raw_b_ls_ts = prof.get("local_storage_timestamps") if isinstance(prof.get("local_storage_timestamps"), dict) else {}
                raw_b_fb_ts = prof.get("firebase_idb_timestamps") if isinstance(prof.get("firebase_idb_timestamps"), dict) else {}
                for ou, kv in (prof.get("local_storage") or {}).items():
                    oh = (urllib.parse.urlsplit(ou).hostname or "").lower()
                    bd = compute_base_domain(oh)
                    if (allowed_bds is None or bd in allowed_bds) and domain_matches_filter(oh, domain_filters, exclude_domain_filters):
                        ls_m[ou] = normalize_telegram_web_local_storage(ou, dict(kv), st)
                        ls_t[ou] = int(raw_b_ls_ts.get(ou, bundle_default_ts_us) or 0)
                for ou, recs in (prof.get("firebase_idb") or {}).items():
                    oh = (urllib.parse.urlsplit(ou).hostname or "").lower()
                    bd = compute_base_domain(oh)
                    if (allowed_bds is None or bd in allowed_bds) and domain_matches_filter(oh, domain_filters, exclude_domain_filters):
                        fb_m[ou] = dict(recs)
                        fb_t[ou] = int(raw_b_fb_ts.get(ou, bundle_default_ts_us) or 0)
                if isinstance(prof.get("local_storage_by_container"), dict):
                    raw_ct_all = prof.get("local_storage_ts_by_container") if isinstance(prof.get("local_storage_ts_by_container"), dict) else {}
                    for cid_str, cm in prof["local_storage_by_container"].items():
                        if not str(cid_str).isdigit() or not isinstance(cm, dict):
                            continue
                        cid_i = int(cid_str)
                        if cid_i >= 0x7FFFFFFF:
                            continue
                        ct_sub = raw_ct_all.get(str(cid_str)) if isinstance(raw_ct_all.get(str(cid_str)), dict) else {}
                        for ou, kv in cm.items():
                            oh = (urllib.parse.urlsplit(ou).hostname or "").lower()
                            bd = compute_base_domain(oh)
                            if (allowed_bds is None or bd in allowed_bds) and domain_matches_filter(oh, domain_filters, exclude_domain_filters):
                                b_ls_by_cid.setdefault(cid_i, {})[ou] = normalize_telegram_web_local_storage(ou, dict(kv), st)
                                b_ls_ts_by_cid.setdefault(cid_i, {})[ou] = int(ct_sub.get(ou, ls_t.get(ou, bundle_default_ts_us)) or 0)
                if isinstance(prof.get("firebase_idb_by_container"), dict):
                    raw_fct_all = prof.get("firebase_idb_ts_by_container") if isinstance(prof.get("firebase_idb_ts_by_container"), dict) else {}
                    for cid_str, cm in prof["firebase_idb_by_container"].items():
                        if not str(cid_str).isdigit() or not isinstance(cm, dict):
                            continue
                        cid_i = int(cid_str)
                        if cid_i >= 0x7FFFFFFF:
                            continue
                        fct_sub = raw_fct_all.get(str(cid_str)) if isinstance(raw_fct_all.get(str(cid_str)), dict) else {}
                        for ou, recs in cm.items():
                            oh = (urllib.parse.urlsplit(ou).hostname or "").lower()
                            bd = compute_base_domain(oh)
                            if (allowed_bds is None or bd in allowed_bds) and domain_matches_filter(oh, domain_filters, exclude_domain_filters):
                                b_fb_by_cid.setdefault(cid_i, {})[ou] = dict(recs)
                                b_fb_ts_by_cid.setdefault(cid_i, {})[ou] = int(fct_sub.get(ou, fb_t.get(ou, bundle_default_ts_us)) or 0)
            src_units.append((pid, plabel, None, cks, st, ls_m, ls_t, fb_m, fb_t))
            src_unit_cid_ls.append((b_ls_by_cid, b_ls_ts_by_cid))
            src_unit_cid_fb.append((b_fb_by_cid, b_fb_ts_by_cid))
        if not src_units:
            src_units.append(("Default", "Bundle", None, [], ProfileImportStats("Default", "Bundle", 0, "Default"), {}, {}, {}, {}))
            src_unit_cid_ls.append(({}, {}))
            src_unit_cid_fb.append(({}, {}))

    elif src_ep is not None and src_ep.engine == "chromium":
        c_profs = src_ep.chromium_profiles
        if low_pf:
            c_profs = [p for p in c_profs if p.dir_name.lower() in low_pf or p.display_name.lower() in low_pf]
            if not c_profs:
                raise MigrationError("未匹配到指定的来源 Chromium Profile。", "arc_profile_not_found")
        ud = src_ep.root_path / "User Data" if (src_ep.root_path / "User Data").is_dir() else src_ep.root_path
        c_spec = src_ep.chromium_spec or infer_chromium_browser_spec(src_ep.root_path)
        pkc = c_spec.keychain_services[0] if c_spec.keychain_services else ("Chrome Safe Storage", "Chrome")
        with EphemeralArcKeyVault(ud, keychain_service=pkc[0], keychain_account=pkc[1], explicit_passphrase=explicit_passphrase, keychain_candidates=c_spec.keychain_services) as src_vault:
            for cp in c_profs:
                dmap = ProfileMapping(cp.dir_name, cp.display_name, list(cp.space_names), 0, cp.display_name, "chromium_source")
                if include_cookies and cp.cookies_db_path.is_file():
                    cks, st = read_and_convert_arc_profile_cookies(
                        cp, dmap, src_vault, now_us=now_us, domain_filters=domain_filters,
                        exclude_domain_filters=exclude_domain_filters, allowed_base_domains=allowed_bds,
                        include_session=include_session, session_ttl_hours=session_ttl_hours,
                        partitioned_mode=partitioned_mode, strip_waf_cookies=strip_waf_cookies,
                        strip_cross_engine_bound=is_cross_engine_mig,
                    )
                else:
                    cks = []
                    st = ProfileImportStats(cp.dir_name, cp.display_name, 0, cp.display_name)
                ls_m, ls_t, fb_m, fb_t = {}, {}, {}, {}
                if include_local_storage:
                    raw_ls, ls_t = read_arc_profile_local_storage(cp.profile_dir, use_cache=False)
                    for ou, kv in sorted(raw_ls.items()):
                        oh = (urllib.parse.urlsplit(ou).hostname or "").lower()
                        bd = compute_base_domain(oh)
                        if (allowed_bds is None or bd in allowed_bds) and domain_matches_filter(oh, domain_filters, exclude_domain_filters):
                            ls_m[ou] = normalize_telegram_web_local_storage(ou, kv, st)
                    raw_fb, fb_t = read_arc_profile_firebase_auth(cp.profile_dir, use_cache=False)
                    for ou, recs in sorted(raw_fb.items()):
                        oh = (urllib.parse.urlsplit(ou).hostname or "").lower()
                        bd = compute_base_domain(oh)
                        if (allowed_bds is None or bd in allowed_bds) and domain_matches_filter(oh, domain_filters, exclude_domain_filters):
                            fb_m[ou] = recs
                src_units.append((cp.dir_name, cp.display_name, cp.profile_dir, cks, st, ls_m, ls_t, fb_m, fb_t))
                src_unit_cid_ls.append(({}, {}))
                src_unit_cid_fb.append(({}, {}))

    elif src_ep is not None and src_ep.engine == "gecko":
        g_profs = src_ep.gecko_profiles
        if low_pf:
            g_profs = [p for p in g_profs if p.name.lower() in low_pf or p.path.name.lower() in low_pf or str(p.path).lower() in low_pf]
            if not g_profs:
                raise MigrationError("未匹配到指定的来源 Firefox/Gecko Profile。", "zen_profile_not_found")
        for gp in g_profs:
            for ci in gp.containers:
                if 0 < ci.user_context_id < 0x7FFFFFFF and ci.name:
                    src_container_names.setdefault(ci.user_context_id, ci.name)
            if include_cookies:
                cks, st = read_and_convert_gecko_profile_cookies(
                    gp, now_us=now_us, domain_filters=domain_filters,
                    exclude_domain_filters=exclude_domain_filters, allowed_base_domains=allowed_bds,
                    include_session=include_session, session_ttl_hours=session_ttl_hours,
                    partitioned_mode=partitioned_mode, strip_waf_cookies=strip_waf_cookies,
                    strip_cross_engine_bound=is_cross_engine_mig,
                )
            else:
                cks = []
                st = ProfileImportStats(gp.name, gp.name, 0, "Default")
            ls_m, ls_t, fb_m, fb_t = {}, {}, {}, {}
            g_ls_by_cid: Dict[int, Dict[str, Dict[str, str]]] = {}
            g_ls_ts_by_cid: Dict[int, Dict[str, int]] = {}
            g_fb_by_cid: Dict[int, Dict[str, Dict[str, Dict[str, Any]]]] = {}
            g_fb_ts_by_cid: Dict[int, Dict[str, int]] = {}
            if include_local_storage:
                ls_cid, ts_cid = read_gecko_profile_local_storage(gp.path)
                for cid in sorted(k for k in ls_cid.keys() if k < 0x7FFFFFFF):
                    om = ls_cid[cid]
                    for ou, kv in sorted(om.items()):
                        oh = (urllib.parse.urlsplit(ou).hostname or "").lower()
                        bd = compute_base_domain(oh)
                        if (allowed_bds is None or bd in allowed_bds) and domain_matches_filter(oh, domain_filters, exclude_domain_filters):
                            norm_kv = normalize_telegram_web_local_storage(ou, kv, st)
                            t_val = int((ts_cid.get(cid) or {}).get(ou, 0))
                            g_ls_by_cid.setdefault(cid, {})[ou] = norm_kv
                            g_ls_ts_by_cid.setdefault(cid, {})[ou] = t_val
                            if cid == 0 or (ou not in (g_ls_by_cid.get(0) or {}) and (ou not in ls_m or t_val > ls_t.get(ou, -1))):
                                ls_m[ou] = norm_kv
                                ls_t[ou] = t_val
                fb_cid, fts_cid = read_gecko_profile_firebase_auth(gp.path)
                for cid in sorted(k for k in fb_cid.keys() if k < 0x7FFFFFFF):
                    om = fb_cid[cid]
                    for ou, recs in sorted(om.items()):
                        oh = (urllib.parse.urlsplit(ou).hostname or "").lower()
                        bd = compute_base_domain(oh)
                        if (allowed_bds is None or bd in allowed_bds) and domain_matches_filter(oh, domain_filters, exclude_domain_filters):
                            ft_val = int((fts_cid.get(cid) or {}).get(ou, 0))
                            g_fb_by_cid.setdefault(cid, {})[ou] = recs
                            g_fb_ts_by_cid.setdefault(cid, {})[ou] = ft_val
                            if cid == 0 or (ou not in (g_fb_by_cid.get(0) or {}) and (ou not in fb_m or ft_val > fb_t.get(ou, -1))):
                                fb_m[ou] = recs
                                fb_t[ou] = ft_val
            src_units.append((gp.name, gp.name, gp.path, cks, st, ls_m, ls_t, fb_m, fb_t))
            src_unit_cid_ls.append((g_ls_by_cid, g_ls_ts_by_cid))
            src_unit_cid_fb.append((g_fb_by_cid, g_fb_ts_by_cid))

    if not src_units and bundle_data is not None:
        src_units.append(("bundle", "会话包", None, [], ProfileImportStats("bundle", "会话包", 0, "Default"), {}, {}, {}, {}))
        src_unit_cid_ls.append(({}, {}))
        src_unit_cid_fb.append(({}, {}))

    if tgt_ep.engine == "chromium":
        tgt_cp = select_chromium_profile(tgt_ep.chromium_profiles, target_profile_selector)
        for _, _, src_pdir, _, _, _, _, _, _ in src_units:
            if src_pdir is not None and src_pdir.resolve() == tgt_cp.profile_dir.resolve():
                raise MigrationError("来源配置与目标配置指向同一个浏览器目录，已阻止自覆盖写入。", "same_profile")

        tgt_spec = tgt_ep.chromium_spec or infer_chromium_browser_spec(tgt_ep.root_path)
        was_running = False
        did_relaunch = False
        captured_hint = target_launch_hint
        write_ok = False

        if not dry_run and is_chromium_running(tgt_ep.root_path, tgt_spec):
            if quit_target:
                was_running = True
                captured_hint = quit_chromium_gracefully(tgt_ep.root_path, tgt_spec) or captured_hint
            else:
                raise MigrationError(
                    f"检测到目标浏览器 {tgt_spec.display_name} 正在运行！请先关闭 {tgt_spec.display_name}，或勾选自动关闭并重启后再导入。",
                    "target_running",
                )

        c_batches: List[Tuple[List[ConvertedCookie], ProfileImportStats]] = []
        c_ls_batches: List[Tuple[List[Tuple[str, Dict[str, str], int]], ProfileImportStats]] = []
        c_fb_batches: List[Tuple[List[Tuple[str, Dict[str, Dict[str, Any]], int, Optional[Path]]], ProfileImportStats]] = []
        touched_idb_names: List[str] = []
        waf_bds: Set[str] = set(allowed_bds or ())

        for _, _, src_pdir, cks, st, ls_m, ls_t, fb_m, fb_t in src_units:
            st.container_name = f"{tgt_spec.display_name} / {tgt_cp.display_name}"
            for c in cks:
                waf_bds.add(c.base_domain)
            for ou_ls in ls_m:
                bd_ls = compute_base_domain((urllib.parse.urlsplit(ou_ls).hostname or "").lower())
                if bd_ls:
                    waf_bds.add(bd_ls)
            for ou_fb in fb_m:
                bd_fb = compute_base_domain((urllib.parse.urlsplit(ou_fb).hostname or "").lower())
                if bd_fb:
                    waf_bds.add(bd_fb)
            c_batches.append((cks, st))
            c_ls_batches.append(([(ou, kv, int(ls_t.get(ou, 0))) for ou, kv in sorted(ls_m.items())], st))
            fb_list: List[Tuple[str, Dict[str, Dict[str, Any]], int, Optional[Path]]] = []
            src_chr_dir = src_pdir if (src_ep and src_ep.engine == "chromium") else None
            for ou, recs in sorted(fb_m.items()):
                stem = _origin_url_to_chromium_idb_dir_stem(ou)
                if stem:
                    touched_idb_names.append(f"{stem}.indexeddb.leveldb")
                    touched_idb_names.append(f"{stem}.indexeddb.blob")
                fb_list.append((ou, recs, int(fb_t.get(ou, 0)), src_chr_dir))
            c_fb_batches.append((fb_list, st))

        ext_plan_idbs: List[str] = []
        ext_plan_ids: List[str] = []
        ext_plan_descs: List[Path] = []
        if include_extensions:
            ext_plan_idbs, ext_plan_ids, ext_plan_descs = plan_chromium_extension_backup_targets(
                src_ep,
                tgt_cp,
                tgt_ep.root_path,
                source_profile_filters=source_profile_filters,
                bundle_data=bundle_data,
                selected_extension_ids=selected_extension_ids,
            )
            touched_idb_names.extend(ext_plan_idbs)

        bk_dir: Optional[Path] = None
        db_ver, verified_tot = 24, None
        c_ext_results: List[Dict[str, Any]] = []
        c_ext_guide: Optional[str] = None
        try:
            if not dry_run:
                bk_dir = create_chromium_backup(
                    tgt_cp,
                    touched_idb_dir_names=touched_idb_names,
                    touched_ext_ids=ext_plan_ids,
                    external_descriptor_paths=ext_plan_descs,
                )

            tgt_ud = tgt_ep.root_path / "User Data" if (tgt_ep.root_path / "User Data").is_dir() else tgt_ep.root_path
            tkc = tgt_spec.keychain_services[0] if tgt_spec.keychain_services else ("Chrome Safe Storage", "Chrome")
            eff_tgt_pw = target_explicit_passphrase if target_explicit_passphrase is not None else explicit_passphrase

            preserved_chr_disc_bds: Set[str] = set()
            if include_local_storage:
                preserved_chr_disc_bds = apply_local_storage_to_chromium(
                    tgt_cp,
                    c_ls_batches,
                    conflict_policy=conflict_policy,
                    source_engine=eff_source_engine,
                    now_us=now_us,
                    dry_run=dry_run,
                )
                apply_firebase_idb_to_chromium(tgt_cp, c_fb_batches, conflict_policy=conflict_policy, now_us=now_us, dry_run=dry_run)

            if include_cookies:
                eff_c_batches = _filter_preserved_cookie_batches(c_batches, preserved_chr_disc_bds)
                with EphemeralArcKeyVault(tgt_ud, keychain_service=tkc[0], keychain_account=tkc[1], explicit_passphrase=eff_tgt_pw, keychain_candidates=tgt_spec.keychain_services) as tgt_vault:
                    db_ver, verified_tot = apply_cookies_to_chromium(tgt_cp, eff_c_batches, tgt_vault, conflict_policy=conflict_policy, dry_run=dry_run)

            if (strip_waf_cookies or (is_cross_engine_mig and "discord.com" not in preserved_chr_disc_bds)) and (include_cookies or include_local_storage) and (c_batches or c_ls_batches or c_fb_batches):
                if exclude_domain_filters:
                    waf_bds = {bd for bd in waf_bds if domain_matches_filter(bd, (), exclude_domain_filters)}
                bds_f = waf_bds if (allowed_bds is not None or domain_filters or exclude_domain_filters) else None
                if strip_waf_cookies:
                    pwaf = purge_chromium_waf_cookies(
                        tgt_cp,
                        target_domains=bds_f,
                        exclude_domain_filters=exclude_domain_filters,
                        purge_cross_engine_dbind=(is_cross_engine_mig and "discord.com" not in preserved_chr_disc_bds),
                        dry_run=dry_run,
                    )
                elif is_cross_engine_mig and "discord.com" not in preserved_chr_disc_bds:
                    pwaf = (
                        purge_chromium_waf_cookies(
                            tgt_cp,
                            target_domains={"discord.com"},
                            purge_cross_engine_dbind=True,
                            dry_run=dry_run,
                        )
                        if (bds_f is None or "discord.com" in bds_f)
                        else 0
                    )
                else:
                    pwaf = 0
                if pwaf > 0:
                    if c_batches:
                        c_batches[0][1].purged_waf += pwaf
                    if not dry_run and tgt_cp.cookies_db_path.is_file():
                        chk = sqlite3.connect(str(tgt_cp.cookies_db_path), timeout=10.0)
                        try:
                            verified_tot = int(chk.execute("SELECT COUNT(*) FROM cookies").fetchone()[0])
                        finally:
                            chk.close()

            if include_extensions and c_batches:
                c_ext_results, c_ext_guide = apply_extensions_to_chromium(
                    src_ep,
                    tgt_cp,
                    tgt_ep.root_path,
                    tgt_spec,
                    c_batches[0][1],
                    source_profile_filters=source_profile_filters,
                    bundle_data=bundle_data,
                    selected_extension_ids=selected_extension_ids,
                    install_missing=install_missing_extensions,
                    conflict_policy=conflict_policy,
                    now_us=now_us,
                    dry_run=dry_run,
                )
            write_ok = not dry_run
        except Exception:
            if not dry_run and bk_dir is not None and not write_ok:
                try:
                    rollback_chromium_backup(
                        tgt_cp.profile_dir,
                        spec=tgt_spec,
                        backup_dir=bk_dir,
                        quit_target=False,
                        relaunch_target=False,
                    )
                except Exception:
                    pass
            raise
        finally:
            if not dry_run:
                clear_runtime_caches()
            if not dry_run and ((was_running and relaunch_target) or (write_ok and open_target_after)):
                did_relaunch = relaunch_chromium_browser(tgt_spec, tgt_ep.root_path, launch_hint=captured_hint, reopen_url=target_reopen_url)

        return ImportRunReport(
            dry_run=dry_run,
            arc_root=str(src_ep.root_path) if src_ep else "bundle",
            zen_profile=str(tgt_cp.profile_dir),
            zen_schema_version=db_ver,
            expiry_unit="Chromium Windows FILETIME (µs, meta v24 SHA-256 domain-bound)",
            backup_dir=str(bk_dir) if bk_dir else None,
            created_containers=[],
            profile_stats=[st for _, st in c_batches],
            verified_target_total=verified_tot,
            target_was_running=was_running,
            target_relaunched=did_relaunch,
            extension_results=c_ext_results,
            pending_extension_guide=c_ext_guide,
        )

    tgt_zp = select_zen_profile(tgt_ep.gecko_profiles, target_profile_selector)
    tgt_g_spec = tgt_ep.gecko_spec or infer_gecko_browser_spec(tgt_zp.path)
    for _, _, src_pdir, _, _, _, _, _, _ in src_units:
        if src_pdir is not None and src_pdir.resolve() == tgt_zp.path.resolve():
            raise MigrationError("来源配置与目标配置指向同一个 Profile 目录，已阻止自覆盖写入。", "same_profile")

    was_running = False
    did_relaunch = False
    captured_hint = target_launch_hint
    write_ok = False

    if not dry_run and is_zen_running(tgt_zp.path):
        if quit_target:
            was_running = True
            captured_hint = quit_zen_gracefully(tgt_zp.path) or captured_hint
        else:
            raise MigrationError(
                f"检测到 {tgt_ep.display_name} 正在运行！请先关闭该浏览器，或开启自动关闭并重启后再导入。",
                "zen_running",
            )

    g_batches: List[Tuple[List[ConvertedCookie], ProfileImportStats]] = []
    g_ls_batches: List[Tuple[List[Tuple[GeckoOriginSpec, Dict[str, str], int]], ProfileImportStats]] = []
    g_fb_batches: List[Tuple[List[Tuple[GeckoOriginSpec, Dict[str, Dict[str, Any]], int]], ProfileImportStats]] = []
    touched_ls: List[str] = []
    waf_cohorts: Set[Tuple[int, str]] = set()
    used_target_cids: Set[int] = set()

    low_cmap: Dict[str, int] = {}
    for cm_k, cm_v in (container_map or {}).items():
        try:
            cm_iv = int(cm_v)
            if 0 <= cm_iv < 0x7FFFFFFF and str(cm_k).strip():
                low_cmap[str(cm_k).strip().lower()] = cm_iv
        except (TypeError, ValueError):
            continue

    def _resolve_mapped_cid(u_pid: str, u_label: str, orig_cid: int) -> int:
        if single_container is not None:
            return single_container
        if low_cmap:
            sc_name = (src_container_names.get(orig_cid) or "").strip().lower()
            for cand_k in (f"{u_pid}:{orig_cid}".lower(), str(orig_cid), sc_name, u_pid.strip().lower(), u_label.strip().lower()):
                if cand_k and cand_k in low_cmap:
                    return low_cmap[cand_k]
        return orig_cid

    for unit_idx, (u_pid, u_label, _, cks, st, ls_m, ls_t, fb_m, fb_t) in enumerate(src_units):
        cid = _resolve_mapped_cid(u_pid, u_label, 0)
        if 0 < cid < 0x7FFFFFFF:
            used_target_cids.add(cid)
        st.user_context_id = cid
        re_cks: List[ConvertedCookie] = []
        for c in cks:
            eff_cid = _resolve_mapped_cid(u_pid, u_label, _extract_user_context_id_from_oa(c.origin_attributes))
            if 0 < eff_cid < 0x7FFFFFFF:
                used_target_cids.add(eff_cid)
            pk = format_gecko_partition_key(_decode_gecko_partition_key_to_top_site(c.origin_attributes)) if c.is_partitioned else None
            c2 = dataclasses.replace(c, origin_attributes=build_origin_attributes(eff_cid, pk))
            re_cks.append(c2)
            waf_cohorts.add((eff_cid, c2.base_domain))
        g_batches.append((re_cks, st))

        unit_ls_by_c, unit_ls_ts_by_c = src_unit_cid_ls[unit_idx] if unit_idx < len(src_unit_cid_ls) else ({}, {})
        p_ls: List[Tuple[GeckoOriginSpec, Dict[str, str], int]] = []
        if single_container is None and unit_ls_by_c:
            for scid, c_om in sorted(unit_ls_by_c.items()):
                dst_scid = _resolve_mapped_cid(u_pid, u_label, scid)
                if 0 < dst_scid < 0x7FFFFFFF:
                    used_target_cids.add(dst_scid)
                c_ts = unit_ls_ts_by_c.get(scid) or {}
                for ou, kv in sorted(c_om.items()):
                    spec = build_gecko_origin_spec(ou, dst_scid)
                    if spec:
                        p_ls.append((spec, kv, int(c_ts.get(ou, 0))))
                        touched_ls.append(spec.dir_name)
                        ls_bd = compute_base_domain((urllib.parse.urlsplit(ou).hostname or "").lower())
                        if ls_bd:
                            waf_cohorts.add((dst_scid, ls_bd))
        else:
            for ou, kv in sorted(ls_m.items()):
                spec = build_gecko_origin_spec(ou, cid)
                if spec:
                    p_ls.append((spec, kv, int(ls_t.get(ou, 0))))
                    touched_ls.append(spec.dir_name)
                    ls_bd = compute_base_domain((urllib.parse.urlsplit(ou).hostname or "").lower())
                    if ls_bd:
                        waf_cohorts.add((cid, ls_bd))
        g_ls_batches.append((p_ls, st))

        unit_fb_by_c, unit_fb_ts_by_c = src_unit_cid_fb[unit_idx] if unit_idx < len(src_unit_cid_fb) else ({}, {})
        p_fb: List[Tuple[GeckoOriginSpec, Dict[str, Dict[str, Any]], int]] = []
        if single_container is None and unit_fb_by_c:
            for scid, fc_om in sorted(unit_fb_by_c.items()):
                dst_fcid = _resolve_mapped_cid(u_pid, u_label, scid)
                if 0 < dst_fcid < 0x7FFFFFFF:
                    used_target_cids.add(dst_fcid)
                fc_ts = unit_fb_ts_by_c.get(scid) or {}
                for ou, recs in sorted(fc_om.items()):
                    spec = build_gecko_origin_spec(ou, dst_fcid)
                    if spec:
                        p_fb.append((spec, recs, int(fc_ts.get(ou, 0))))
                        touched_ls.append(spec.dir_name)
                        fb_bd = compute_base_domain((urllib.parse.urlsplit(ou).hostname or "").lower())
                        if fb_bd:
                            waf_cohorts.add((dst_fcid, fb_bd))
        else:
            for ou, recs in sorted(fb_m.items()):
                spec = build_gecko_origin_spec(ou, cid)
                if spec:
                    p_fb.append((spec, recs, int(fb_t.get(ou, 0))))
                    touched_ls.append(spec.dir_name)
                    fb_bd = compute_base_domain((urllib.parse.urlsplit(ou).hostname or "").lower())
                    if fb_bd:
                        waf_cohorts.add((cid, fb_bd))
        g_fb_batches.append((p_fb, st))
        if allowed_bds is not None:
            for bd_item in allowed_bds:
                waf_cohorts.add((cid, bd_item))
                for ucid in used_target_cids:
                    waf_cohorts.add((ucid, bd_item))

    g_ext_dirs: List[str] = []
    g_ext_xpis: List[str] = []
    if include_extensions:
        g_ext_dirs, g_ext_xpis = plan_gecko_extension_backup_targets(
            src_ep,
            tgt_zp,
            source_profile_filters=source_profile_filters,
            bundle_data=bundle_data,
            selected_extension_ids=selected_extension_ids,
        )
        touched_ls.extend(g_ext_dirs)

    bk_dir = None
    g_created_containers: List[ZenContainerInfo] = []
    schema_ver, verified_tot = tgt_zp.schema_version, None
    g_ext_results: List[Dict[str, Any]] = []
    try:
        bk_dir = (
            create_zen_backup(
                tgt_zp,
                touched_ls_dir_names=touched_ls,
                include_extensions=include_extensions,
                touched_xpi_names=g_ext_xpis,
            )
            if not dry_run
            else None
        )
        if not dry_run and auto_create_containers and used_target_cids and (include_cookies or include_local_storage):
            synth_c_mappings = [
                ProfileMapping(
                    arc_dir_name=f"cid_{ucid}",
                    arc_display_name=src_container_names.get(ucid, f"Container #{ucid}"),
                    arc_spaces=[],
                    user_context_id=ucid,
                    container_name=src_container_names.get(ucid, f"Container #{ucid}"),
                    match_reason="preserve_source_gecko_container",
                    needs_container_creation=True,
                )
                for ucid in sorted(used_target_cids)
            ]
            g_created_containers = ensure_zen_containers_written(tgt_zp.containers_path, synth_c_mappings)
        preserved_g_disc_bds: Set[str] = set()
        if include_local_storage:
            preserved_g_disc_bds = apply_local_storage_to_zen(
                tgt_zp,
                g_ls_batches,
                conflict_policy=conflict_policy,
                source_engine=eff_source_engine,
                now_us=now_us,
                dry_run=dry_run,
            )
            apply_firebase_idb_to_zen(tgt_zp, g_fb_batches, conflict_policy=conflict_policy, now_us=now_us, dry_run=dry_run)
        if include_cookies:
            eff_g_batches = _filter_preserved_cookie_batches(g_batches, preserved_g_disc_bds)
            schema_ver, verified_tot = apply_cookies_to_zen(tgt_zp, eff_g_batches, conflict_policy=conflict_policy, dry_run=dry_run)
        else:
            schema_ver, verified_tot = tgt_zp.schema_version, None
        if (strip_waf_cookies or (is_cross_engine_mig and "discord.com" not in preserved_g_disc_bds)) and (include_cookies or include_local_storage) and (g_batches or g_ls_batches or g_fb_batches):
            if domain_filters and not waf_cohorts:
                for raw_df in expand_domain_filters_with_sso(domain_filters):
                    bd_df = compute_base_domain(raw_df.lstrip("*."))
                    if bd_df and domain_matches_filter(bd_df, (), exclude_domain_filters):
                        for active_cid in ({0} | used_target_cids):
                            waf_cohorts.add((active_cid, bd_df))
            if exclude_domain_filters:
                waf_cohorts = {(c_i, bd_i) for c_i, bd_i in waf_cohorts if domain_matches_filter(bd_i, (), exclude_domain_filters)}
            cf = waf_cohorts if (allowed_bds is not None or domain_filters or exclude_domain_filters) else None
            if strip_waf_cookies:
                pw = purge_zen_waf_cookies(
                    tgt_zp,
                    target_cohorts=cf,
                    exclude_domain_filters=exclude_domain_filters,
                    purge_cross_engine_dbind=(is_cross_engine_mig and "discord.com" not in preserved_g_disc_bds),
                    dry_run=dry_run,
                )
            elif is_cross_engine_mig and "discord.com" not in preserved_g_disc_bds:
                disc_cf = {(cid, "discord.com") for cid, bd in (cf or {(0, "discord.com")}) if bd == "discord.com"}
                pw = (
                    purge_zen_waf_cookies(
                        tgt_zp,
                        target_cohorts=disc_cf if cf is not None else {(0, "discord.com")},
                        purge_cross_engine_dbind=True,
                        dry_run=dry_run,
                    )
                    if (cf is None or disc_cf)
                    else 0
                )
            else:
                pw = 0
            if pw > 0:
                if g_batches:
                    g_batches[0][1].purged_waf += pw
                if not dry_run and tgt_zp.cookies_db_path.is_file():
                    chk = sqlite3.connect(str(tgt_zp.cookies_db_path), timeout=10.0)
                    try:
                        verified_tot = int(chk.execute("SELECT COUNT(*) FROM moz_cookies").fetchone()[0])
                    finally:
                        chk.close()
        if not dry_run and (include_cookies or include_local_storage):
            u_cache_bds: Optional[Set[str]] = (
                {bd for _, bd in waf_cohorts if bd}
                if (allowed_bds is not None or domain_filters or exclude_domain_filters)
                else None
            )
            eff_u_excl_bds = preserved_g_disc_bds | {compute_base_domain(d.lstrip("*.")) for d in exclude_domain_filters if compute_base_domain(d.lstrip("*."))}
            purge_gecko_http_cache2(
                tgt_zp.path,
                target_base_domains=u_cache_bds,
                exclude_base_domains=eff_u_excl_bds,
                dry_run=False,
            )
            sanitize_gecko_sessionstore_for_domains(
                tgt_zp.path,
                target_base_domains=u_cache_bds,
                exclude_base_domains=eff_u_excl_bds,
                dry_run=False,
            )
            ensure_gecko_proxy_websocket_prefs(tgt_zp.path, dry_run=False)
            ensure_gecko_discord_persistent_permissions(tgt_zp.path, dry_run=False)
        if include_extensions and g_batches:
            g_ext_results = apply_extensions_to_gecko(
                src_ep,
                tgt_zp,
                g_batches[0][1],
                source_profile_filters=source_profile_filters,
                bundle_data=bundle_data,
                selected_extension_ids=selected_extension_ids,
                install_missing=install_missing_extensions,
                conflict_policy=conflict_policy,
                now_us=now_us,
                dry_run=dry_run,
                backup_dir=bk_dir,
            )
        write_ok = not dry_run
    except Exception:
        if not dry_run and bk_dir is not None and not write_ok:
            try:
                rollback_zen_backup(
                    tgt_zp,
                    backup_dir=bk_dir,
                    quit_zen=False,
                    relaunch_zen=False,
                )
            except Exception:
                pass
        raise
    finally:
        if not dry_run:
            clear_runtime_caches()
        if not dry_run and ((was_running and relaunch_target) or (write_ok and open_target_after)):
            did_relaunch = relaunch_gecko_browser(tgt_g_spec, tgt_zp.path, launch_hint=captured_hint, reopen_url=target_reopen_url)

    return ImportRunReport(
        dry_run=dry_run,
        arc_root=str(src_ep.root_path) if src_ep else "bundle",
        zen_profile=str(tgt_zp.path),
        zen_schema_version=schema_ver,
        expiry_unit="milliseconds (Gecko Schema 16+)" if schema_ver >= 16 else "seconds (Legacy Schema <=15)",
        backup_dir=str(bk_dir) if bk_dir else None,
        created_containers=g_created_containers,
        profile_stats=[st for _, st in g_batches],
        verified_target_total=verified_tot,
        target_was_running=was_running,
        target_relaunched=did_relaunch,
        extension_results=g_ext_results,
    )



def run_cookie_migration(
    *,
    arc_path: Any = None,
    zen_path: Any = None,
    zen_profile_selector: Optional[str] = None,
    arc_profile_filters: Sequence[str] = (),
    bundle_data: Optional[Dict[str, Any]] = None,
    domain_filters: Sequence[str] = (),
    exclude_domain_filters: Sequence[str] = (),
    selected_base_domains: Optional[Sequence[str]] = None,
    only_auth_sites: bool = False,
    skip_tracker_domains: bool = False,
    container_map: Optional[Dict[str, int]] = None,
    single_container: Optional[int] = None,
    auto_create_containers: bool = True,
    conflict_policy: str = "overwrite",
    include_cookies: bool = True,
    include_session: bool = False,
    include_local_storage: bool = True,
    include_extensions: bool = False,
    selected_extension_ids: Optional[Sequence[str]] = None,
    install_missing_extensions: bool = True,
    strip_waf_cookies: bool = True,
    auto_link_sso: bool = True,
    session_ttl_hours: float = 24.0,
    partitioned_mode: str = "convert",
    dry_run: bool = False,
    quit_zen: bool = False,
    relaunch_target: bool = True,
    open_target_after: bool = False,
    target_launch_hint: Optional[str] = None,
    target_reopen_url: Optional[str] = None,
    explicit_passphrase: Optional[str] = None,
    target_explicit_passphrase: Optional[str] = None,
) -> ImportRunReport:
    return run_universal_session_migration(
        source_selector=arc_path,
        target_selector=zen_path,
        target_profile_selector=zen_profile_selector,
        source_profile_filters=arc_profile_filters,
        bundle_data=bundle_data,
        domain_filters=domain_filters,
        exclude_domain_filters=exclude_domain_filters,
        selected_base_domains=selected_base_domains,
        only_auth_sites=only_auth_sites,
        skip_tracker_domains=skip_tracker_domains,
        container_map=container_map,
        single_container=single_container,
        auto_create_containers=auto_create_containers,
        conflict_policy=conflict_policy,
        include_cookies=include_cookies,
        include_session=include_session,
        include_local_storage=include_local_storage,
        include_extensions=include_extensions,
        selected_extension_ids=selected_extension_ids,
        install_missing_extensions=install_missing_extensions,
        strip_waf_cookies=strip_waf_cookies,
        auto_link_sso=auto_link_sso,
        session_ttl_hours=session_ttl_hours,
        partitioned_mode=partitioned_mode,
        dry_run=dry_run,
        quit_target=quit_zen,
        relaunch_target=relaunch_target,
        open_target_after=open_target_after,
        target_launch_hint=target_launch_hint,
        target_reopen_url=target_reopen_url,
        explicit_passphrase=explicit_passphrase,
        target_explicit_passphrase=target_explicit_passphrase,
    )


def print_scan_overview(
    arc_root: Path,
    arc_profiles: Sequence[ArcProfileInfo],
    zen_profiles: Sequence[ZenProfileInfo],
    selected_zen: ZenProfileInfo,
    mappings: Sequence[ProfileMapping],
    *,
    source_name: str = "Chromium",
    target_name: str = "Firefox/Gecko",
) -> None:
    print("=" * 78)
    print(f"  browser-sessions v{TOOL_VERSION} — 跨浏览器全向登录会话互导与导入/导出工作台")
    print("=" * 78)
    print(f"\n[1] {source_name} 数据源目录: {arc_root}")
    for p in arc_profiles:
        spaces_str = f" | Spaces: {', '.join(p.space_names)}" if p.space_names else ""
        email_str = f" <{p.account_email}>" if p.account_email else ""
        ls_str = f" | Local Storage: {p.ls_origins_count} 源 ({p.ls_keys_count} 键)" if p.ls_origins_count else ""
        print(f"    - {p.dir_name} ({p.display_name}{email_str}): Cookie {p.total_rows} 条 (加密 {p.encrypted_rows}){ls_str}{spaces_str}")

    print(f"\n[2] {target_name} 目标配置 ({len(zen_profiles)} 个已发现，当前选中 `*`):")
    for zp in zen_profiles:
        mark = "*" if zp.path == selected_zen.path else " "
        unit = "毫秒 ms (Firefox 142+)" if zp.schema_version >= 16 else "秒 s (旧版)"
        running_tag = " [正在运行!]" if is_zen_running(zp.path) else ""
        print(f"   {mark} {zp.name} -> {zp.path}{running_tag}")
        print(f"       Schema v{zp.schema_version} (expiry={unit}) | 公开容器: {len(zp.containers)} 个 | Spaces: {len(zp.workspaces)} 个")

    print(f"\n[3] {source_name} Profile -> {target_name} 容器 (userContextId) 自动对齐映射:")
    for m in mappings:
        cid_tag = "userContextId=0 (无前缀)" if m.user_context_id == 0 else f"^userContextId={m.user_context_id}"
        new_tag = " [导入时自动新建]" if m.needs_container_creation else ""
        print(f"    - {source_name} '{m.arc_dir_name}' ({m.arc_display_name})  ==>  {target_name} 容器 '{m.container_name}' ({cid_tag}){new_tag}")
        print(f"      依据: {m.match_reason}")
    print("=" * 78 + "\n")


def usable_site_entry_totals(
    s: SiteCatalogEntry,
    *,
    include_session: bool = True,
    include_local_storage: bool = True,
    strip_waf_cookies: bool = True,
    include_partitioned: bool = True,
) -> Dict[str, int]:
    ortho_sum = (
        s.non_waf_unpart_persistent_count
        + s.non_waf_unpart_session_count
        + s.non_waf_part_persistent_count
        + s.non_waf_part_session_count
        + s.waf_unpart_persistent_count
        + s.waf_unpart_session_count
        + s.waf_part_persistent_count
        + s.waf_part_session_count
    )
    if ortho_sum > 0 or ((s.persistent_count + s.session_count) == 0):
        p_cnt = (
            s.non_waf_unpart_persistent_count
            + (s.non_waf_part_persistent_count if include_partitioned else 0)
            + (0 if strip_waf_cookies else s.waf_unpart_persistent_count)
            + ((s.waf_part_persistent_count if include_partitioned else 0) if not strip_waf_cookies else 0)
        )
        s_cnt = (
            (
                s.non_waf_unpart_session_count
                + (s.non_waf_part_session_count if include_partitioned else 0)
                + (0 if strip_waf_cookies else s.waf_unpart_session_count)
                + ((s.waf_part_session_count if include_partitioned else 0) if not strip_waf_cookies else 0)
            )
            if include_session
            else 0
        )
    else:
        raw_ck = s.persistent_count + (s.session_count if include_session else 0)
        if strip_waf_cookies:
            raw_ck = max(0, raw_ck - s.waf_cookie_count)
        p_cnt = min(s.persistent_count, raw_ck)
        s_cnt = max(0, raw_ck - p_cnt)
    ck_tot = p_cnt + s_cnt
    ls_cnt = s.ls_key_count if include_local_storage else 0
    idb_cnt = len(s.idb_auth_keys) if include_local_storage else 0
    return {
        "persistent": p_cnt,
        "session": s_cnt,
        "cookies": ck_tot,
        "ls": ls_cnt,
        "idb": idb_cnt,
        "total": ck_tot + ls_cnt + idb_cnt,
    }


def print_sites_table(
    catalog: Sequence[SiteCatalogEntry],
    limit: int = 60,
    *,
    source_name: str = "来源",
    target_name: str = "目标",
    strip_waf_cookies: bool = True,
    include_session: bool = True,
    include_local_storage: bool = True,
    include_partitioned: bool = True,
) -> None:
    eff_catalog = [
        s
        for s in catalog
        if usable_site_entry_totals(
            s,
            include_session=include_session,
            include_local_storage=include_local_storage,
            strip_waf_cookies=strip_waf_cookies,
            include_partitioned=include_partitioned,
        )["total"]
        > 0
    ]
    auth_total = sum(1 for s in eff_catalog if s.has_auth_signal)
    missing_total = sum(
        1 for s in eff_catalog if s.zen_existing_count == 0 and s.zen_ls_key_count == 0 and not s.zen_idb_exists
    )
    ls_sites = sum(1 for s in eff_catalog if s.ls_key_count > 0)
    print("=" * 96)
    print(
        f"  {source_name} 站点目录 (共 {len(eff_catalog)} 个独立站点 | 含登录凭证: {auth_total} 个 | 含 Local Storage: {ls_sites} 个 | {target_name} 未收录: {missing_total} 个)"
    )
    print("=" * 96)
    print(f"  {'站点主域名 (baseDomain)':<28} {'Cookies':<11} {'LocalStorage':<14} {'状态标记':<18} {'代表凭证键'}")
    print("-" * 96)
    shown = eff_catalog[:limit] if limit > 0 else eff_catalog
    for s in shown:
        u_tot = usable_site_entry_totals(
            s,
            include_session=include_session,
            include_local_storage=include_local_storage,
            strip_waf_cookies=strip_waf_cookies,
            include_partitioned=include_partitioned,
        )
        cnt_str = f"{u_tot['persistent']}P" + (f"+{u_tot['session']}S" if u_tot["session"] else "")
        ls_str = f"{s.ls_key_count} 键" if s.ls_key_count else "-"
        tags = []
        if s.has_auth_signal:
            tags.append("[登录凭证]")
        elif s.is_tracker_domain:
            tags.append("[追踪域]")
        if s.zen_existing_count == 0 and s.zen_ls_key_count == 0 and not s.zen_idb_exists:
            tags.append(f"[{target_name}缺失]")
        elif s.arc_has_newer:
            tags.append(f"[{source_name}较新]")
        else:
            tags.append(f"[{target_name}:{s.zen_existing_count}]")
        tag_str = "".join(tags)
        sample_keys = ", ".join((s.auth_cookie_names + s.ls_auth_keys)[:3] or s.cookie_names[:3])
        if len(sample_keys) > 24:
            sample_keys = sample_keys[:21] + "..."
        print(f"  {s.base_domain:<28} {cnt_str:<11} {ls_str:<14} {tag_str:<18} {sample_keys}")
    if limit > 0 and len(eff_catalog) > limit:
        print(f"  ... 其余 {len(eff_catalog) - limit} 个站点已省略（加 --limit 0 查看全部，或运行 --gui 打开工作台）")
    print("=" * 96 + "\n")


def print_import_report(report: ImportRunReport) -> None:
    mode_banner = "【DRY-RUN 预演报告（未修改任何目标浏览器文件）】" if report.dry_run else "【正式导入完成报告】"
    print("\n" + "=" * 78)
    print(f"  {mode_banner}")
    print("=" * 78)
    print(f"  目标浏览器配置    : {report.zen_profile}")
    print(f"  Cookie 存储格式   : Schema v{report.zen_schema_version} | expiry 单位: {report.expiry_unit}")
    if report.backup_dir:
        print(f"  自动备份目录      : {report.backup_dir}")
    if report.created_containers:
        c_list = ", ".join(f"{c.name} (#{c.user_context_id})" for c in report.created_containers)
        print(f"  新建容器          : {c_list}")
    if not report.dry_run:
        if report.target_relaunched and report.target_was_running:
            print("  目标浏览器状态    : 导入完成后已自动重启")
        elif report.target_relaunched:
            print("  目标浏览器状态    : 导入完成后已自动启动")
        elif report.target_was_running:
            print("  目标浏览器状态    : 导入前已自动关闭（按参数保持关闭）")

    print("-" * 78)
    for st in report.profile_stats:
        cid_str = "Default(0)" if st.user_context_id == 0 else f"#{st.user_context_id}"
        print(f"  * 来源 [{st.arc_profile} / {st.arc_display_name}] -> 目标 [{st.container_name} {cid_str}]")
        print(
            f"      Cookies       : 读取 {st.read_total} | 新增 {st.added} | 覆盖更新 {st.updated} | 清理旧残余 {st.purged_stale} | 跳过 {st.skipped_existing}"
        )
        print(
            f"      Local Storage : 写入源 {st.ls_origins_written} 个 | 新增键 {st.ls_keys_added} | 覆盖键 {st.ls_keys_updated} | 跳过键 {st.ls_keys_skipped}"
        )
        if st.idb_origins_written or st.telegram_idb_cleaned:
            print(
                f"      IndexedDB 适配: Firebase 鉴权写入 {st.idb_origins_written} 源 ({st.idb_records_written} 项) | Telegram 旧缓存清理 {st.telegram_idb_cleaned} 处"
            )
        if st.skipped_waf or st.purged_waf:
            print(
                f"      WAF 指纹剥离  : 跳过源端瞬态盾 {st.skipped_waf} 条 | 清理目标残留盾 {st.purged_waf} 条"
            )
        if st.extensions_installed or st.extensions_updated or st.extensions_skipped or st.ext_storage_keys_written:
            print(
                f"      拓展与配置    : 新装 {st.extensions_installed} 个 | 同步已有 {st.extensions_updated} 个 | "
                f"跳过 {st.extensions_skipped} 个 | 写入配置键 {st.ext_storage_keys_written} 项"
                + (f" (含样式/IDB {st.ext_idb_items_written} 项)" if st.ext_idb_items_written else "")
            )
        for w_msg in st.warnings:
            print(f"      [提示]        : {w_msg}")
        if st.domain_counts:
            top_domains = sorted(st.domain_counts.items(), key=lambda kv: (-kv[1], kv[0]))[:10]
            top_str = ", ".join(f"{d} ({cnt})" for d, cnt in top_domains)
            print(f"      命中站点      : {top_str}")

    totals = report.summary_totals()
    print("-" * 78)
    print(
        f"  合计 => Cookie 新增: {totals['added']} | 更新: {totals['updated']} | 清理旧残余: {totals['purged_stale']} | "
        f"Local Storage 写入源: {totals['ls_origins_written']} (键 +{totals['ls_keys_added']}/~{totals['ls_keys_updated']})"
    )
    if report.verified_target_total is not None:
        print(f"  目标库校验 => 存储库完整性校验通过，当前有效 Cookie 总数: {report.verified_target_total}")
    if report.backup_dir and not report.dry_run:
        print("  回滚指令   => 如需恢复导入前状态，运行: python3 browser_sessions.py rollback --quit-target")
    print("=" * 78 + "\n")


GUI_TEMPLATE = r"""<!doctype html>
<html lang="zh-CN">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>browser-sessions v__TOOL_VERSION__ — 可视化站点筛选与跨浏览器全向登录会话互导工作台</title>
<script>
(function() {
  var saved = null;
  try { saved = localStorage.getItem("arc2zen_theme"); } catch (e) {}
  if (saved === "light" || saved === "dark") {
    document.documentElement.setAttribute("data-theme", saved);
  } else {
    var dark = false;
    try { dark = Boolean(window.matchMedia && window.matchMedia("(prefers-color-scheme: dark)").matches); } catch (e) {}
    document.documentElement.setAttribute("data-theme", dark ? "dark" : "light");
  }
})();
</script>
<style>
:root, [data-theme="light"] {
  --bg: #F6F5F2;
  --surface: #FFFFFF;
  --surface-subtle: #EFECE6;
  --surface-hover: #F3F1EC;
  --surface-selected: #EBE8E0;
  --border: #E2DFD7;
  --border-strong: #C5C1B5;
  --ink: #161615;
  --ink-secondary: #575653;
  --ink-muted: #86847E;
  --dot-ok: #1F7A4C;
  --dot-warn: #AD6800;
  --dot-danger: #C4322B;
  --tag-auth-bg: #EAE7DF;
  --tag-auth-border: #C4C0B4;
  --danger-bg: #FCECE9;
  --danger-border: #E4B4AE;
  --danger-ink: #9E221B;
  --warn-bg: #FAF1E0;
  --warn-border: #E0C795;
  --warn-ink: #875100;
  --ok-bg: #E8F3EC;
  --ok-border: #B4D5C1;
  --ok-ink: #185D3A;
  color-scheme: light;
}
:root[data-theme="dark"], [data-theme="dark"] {
  --bg: #111110;
  --surface: #181817;
  --surface-subtle: #21211F;
  --surface-hover: #1D1D1B;
  --surface-selected: #252522;
  --border: #2C2C29;
  --border-strong: #42413C;
  --ink: #EDEDEA;
  --ink-secondary: #A3A29C;
  --ink-muted: #6E6D68;
  --dot-ok: #3FB950;
  --dot-warn: #D29922;
  --dot-danger: #F85149;
  --tag-auth-bg: #272724;
  --tag-auth-border: #4A4943;
  --danger-bg: #2B1717;
  --danger-border: #5E2828;
  --danger-ink: #FF948E;
  --warn-bg: #292113;
  --warn-border: #59441D;
  --warn-ink: #E3B341;
  --ok-bg: #14261B;
  --ok-border: #264D34;
  --ok-ink: #63C777;
  color-scheme: dark;
}
*, *::before, *::after { box-sizing: border-box; }
[hidden] { display: none !important; }
html, body {
  margin: 0; padding: 0; min-height: 100vh; width: 100%; overflow-x: hidden; overflow-x: clip;
  background: var(--bg); color: var(--ink);
  font-family: -apple-system, BlinkMacSystemFont, "SF Pro Text", "Inter", "PingFang SC", "Hiragino Sans GB", sans-serif;
  font-size: 12.5px; line-height: 1.45; -webkit-font-smoothing: antialiased;
}
.mono { font-family: "SF Mono", ui-monospace, Menlo, Consolas, monospace; font-variant-numeric: tabular-nums; }
.app-shell { min-height: 100vh; width: 100%; display: flex; flex-direction: column; overflow-x: hidden; overflow-x: clip; }

.topbar { position: sticky; top: 0; z-index: 40; background: var(--surface); border-bottom: 1px solid var(--border); flex-shrink: 0; }
.topbar-inner {
  max-width: 1360px; margin: 0 auto; padding: 7px 18px;
  display: flex; align-items: center; justify-content: space-between; gap: 12px; flex-wrap: nowrap;
}
.brand-group { display: flex; align-items: center; gap: 8px; min-width: 0; flex: 1; overflow: hidden; }
.brand-title { font-size: 13.5px; font-weight: 600; letter-spacing: -0.02em; color: var(--ink); flex-shrink: 0; }
.version-tag {
  display: inline-flex; align-items: center; height: 18px; padding: 0 5px;
  font-size: 11px; color: var(--ink-secondary); background: var(--surface-subtle);
  border: 1px solid var(--border); border-radius: 4px; flex-shrink: 0;
}
.v-sep { width: 1px; height: 14px; background: var(--border); flex-shrink: 0; }
.brand-caption { color: var(--ink-secondary); font-size: 12px; white-space: nowrap; overflow: hidden; text-overflow: ellipsis; min-width: 0; }
.topbar-controls { display: flex; align-items: center; gap: 6px; flex-shrink: 0; }
.field-inline { display: inline-flex; align-items: center; gap: 5px; min-width: 0; }
.field-label { color: var(--ink-muted); font-size: 11.5px; white-space: nowrap; flex-shrink: 0; }

select, input[type="text"] {
  height: 28px; padding: 0 8px; font-family: inherit; font-size: 12px;
  color: var(--ink); background: var(--surface); border: 1px solid var(--border);
  border-radius: 4px; outline: none; transition: border-color 0.12s ease;
}
select {
  -webkit-appearance: none; appearance: none;
  padding-right: 25px; cursor: pointer; text-overflow: ellipsis;
  background-image: url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' width='12' height='12' viewBox='0 0 12 12' fill='none' stroke='%2386847E' stroke-width='1.5' stroke-linecap='round' stroke-linejoin='round'%3E%3Cpath d='M3 4.5L6 7.5L9 4.5'/%3E%3C/svg%3E");
  background-repeat: no-repeat; background-position: right 7px center; background-size: 12px 12px;
}
select:disabled { opacity: 0.52; cursor: not-allowed; }
select option, select optgroup { background: var(--surface); color: var(--ink); }
select optgroup { color: var(--ink-muted); font-weight: 600; }
select:hover:not(:disabled), input[type="text"]:hover { border-color: var(--border-strong); }
select:focus, input[type="text"]:focus { border-color: var(--ink); }
#sourceBrowser, #targetBrowser { min-width: 136px; max-width: 245px; font-weight: 500; }
#zenProfile { min-width: 170px; max-width: 340px; font-size: 12px; }
#conflictPolicy { max-width: 164px; }

.status-badge {
  display: inline-flex; align-items: center; gap: 6px; height: 28px; padding: 0 9px;
  background: var(--surface-subtle); border: 1px solid var(--border); border-radius: 4px;
  font-size: 11.5px; color: var(--ink-secondary); white-space: nowrap; max-width: 285px; overflow: hidden;
  margin-left: auto; transition: background-color 0.12s ease, border-color 0.12s ease, color 0.12s ease;
}
.status-badge.is-updating {
  background: var(--warn-bg); border-color: var(--warn-border); color: var(--warn-ink);
}
#zenStatusText { overflow: hidden; text-overflow: ellipsis; white-space: nowrap; min-width: 0; }
.status-dot { width: 6px; height: 6px; border-radius: 50%; background: var(--ink-muted); flex-shrink: 0; display: inline-block; }
.status-dot.is-ok { background: var(--dot-ok); }
.status-dot.is-warn { background: var(--dot-warn); }
.status-dot.is-danger { background: var(--dot-danger); }

.btn {
  display: inline-flex; align-items: center; justify-content: center; gap: 6px;
  height: 28px; padding: 0 11px; font-family: inherit; font-size: 12px; font-weight: 500;
  color: var(--ink); background: var(--surface); border: 1px solid var(--border);
  border-radius: 4px; cursor: pointer; white-space: nowrap; user-select: none;
  transition: background-color 0.1s ease, border-color 0.1s ease;
}
.btn:hover:not(:disabled) { background: var(--surface-hover); border-color: var(--border-strong); }
.btn:disabled { opacity: 0.42; cursor: not-allowed; }
.btn-icon { width: 28px; padding: 0; }
.btn-primary { background: var(--ink); color: var(--bg); border-color: var(--ink); }
.btn-primary:hover:not(:disabled) { background: var(--ink); color: var(--bg); opacity: 0.88; border-color: var(--ink); }
.btn-danger-armed { background: var(--danger-bg); color: var(--danger-ink); border-color: var(--danger-border); }
.btn-subtle { height: 24px; padding: 0 8px; font-size: 11.5px; color: var(--ink-secondary); background: transparent; border-color: transparent; }
.btn-subtle:hover:not(:disabled) { color: var(--ink); background: var(--surface-subtle); border-color: var(--border); }
.btn-subtle.is-active { color: var(--ink); background: var(--surface-subtle); border-color: var(--border-strong); font-weight: 500; }
#refreshBtn.is-loading .svg-icon { animation: spin 0.65s linear infinite; }

.svg-icon {
  width: 13.5px; height: 13.5px; stroke: currentColor; stroke-width: 1.5;
  fill: none; stroke-linecap: round; stroke-linejoin: round; flex-shrink: 0;
}
.svg-xs { width: 11.5px; height: 11.5px; }
[data-theme="dark"] .icon-sun { display: inline-block; }
[data-theme="dark"] .icon-moon { display: none; }
[data-theme="light"] .icon-sun { display: none; }
[data-theme="light"] .icon-moon { display: inline-block; }

.workspace {
  flex: 1; width: 100%; max-width: 1360px; margin: 0 auto;
  padding: 10px 18px 14px; display: flex; flex-direction: column; gap: 8px; min-width: 0;
}

.notice-bar {
  display: flex; align-items: center; justify-content: space-between; gap: 12px;
  padding: 7px 12px; border-radius: 6px; border: 1px solid var(--border);
  background: var(--surface); font-size: 12px; flex-shrink: 0;
}
.notice-bar[hidden] { display: none; }
.notice-bar.is-error { background: var(--danger-bg); border-color: var(--danger-border); color: var(--danger-ink); }
.notice-bar.is-ok { background: var(--ok-bg); border-color: var(--ok-border); color: var(--ok-ink); }
.notice-bar.is-warn { background: var(--warn-bg); border-color: var(--warn-border); color: var(--warn-ink); }
.notice-content { display: flex; align-items: center; gap: 8px; min-width: 0; flex: 1; }
#noticeText { min-width: 0; overflow-wrap: anywhere; word-break: break-word; }
#noticeCloseBtn { flex-shrink: 0; }

.panel { background: var(--surface); border: 1px solid var(--border); border-radius: 6px; min-width: 0; flex-shrink: 0; }
.workbench-row {
  padding: 6px 12px; display: flex; align-items: center; justify-content: space-between; gap: 6px 12px; flex-wrap: wrap; min-width: 0;
}
.workbench-row + .workbench-row { border-top: 1px solid var(--border); }
.browser-route-cluster {
  display: flex; align-items: center; gap: 8px; flex-wrap: wrap; min-width: 0; width: 100%;
}
.route-endpoint {
  display: inline-flex; align-items: center; gap: 6px; min-width: 0;
}
.swap-route-btn {
  height: 28px; padding: 0 9px; font-size: 11.5px; flex-shrink: 0;
}
.route-tools {
  display: flex; align-items: center; gap: 4px; flex-shrink: 0; flex-wrap: wrap; margin-left: auto;
}
.source-profiles-cluster {
  display: flex; align-items: center; gap: 8px; flex: 1; min-width: 0;
}
.strip-title { color: var(--ink-muted); font-size: 11.5px; font-weight: 500; white-space: nowrap; flex-shrink: 0; }
.profiles-list { display: flex; align-items: center; gap: 6px; flex-wrap: wrap; min-width: 0; flex: 1; max-height: 68px; overflow-y: auto; transition: opacity 0.12s ease; }
.profiles-list.is-loading { opacity: 0.52; pointer-events: none; }

.prof-chip {
  display: inline-flex; align-items: center; gap: 6px; padding: 3px 8px;
  background: var(--surface); border: 1px solid var(--border); border-radius: 4px;
  cursor: pointer; user-select: none; max-width: 100%; min-width: 0;
}
.prof-chip.is-checked { background: var(--surface-subtle); border-color: var(--border-strong); }
.prof-chip input[type="checkbox"] { margin: 0; width: 13px; height: 13px; accent-color: var(--ink); cursor: pointer; flex-shrink: 0; }
.prof-name { font-weight: 500; color: var(--ink); max-width: 150px; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
.prof-container {
  font-size: 11px; padding: 1px 5px; background: var(--surface);
  border: 1px solid var(--border); border-radius: 4px; color: var(--ink-secondary);
  max-width: 140px; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; flex-shrink: 0;
}
.prof-metrics { font-size: 11px; color: var(--ink-muted); white-space: nowrap; flex-shrink: 0; }

.mapping-drawer { border-top: 1px solid var(--border); background: var(--surface-subtle); padding: 8px 12px 10px; max-height: 170px; overflow-y: auto; overflow-x: auto; }
.mapping-drawer[hidden] { display: none; }
.mapping-table { width: 100%; border-collapse: collapse; font-size: 11.5px; background: var(--surface); border: 1px solid var(--border); table-layout: fixed; }
.mapping-table th, .mapping-table td { padding: 5px 8px; text-align: left; border-bottom: 1px solid var(--border); overflow-wrap: anywhere; word-break: break-word; }
.mapping-table th { font-weight: 500; color: var(--ink-muted); background: var(--surface-subtle); }
.mapping-table tr:last-child td { border-bottom: none; }

.options-wrap { display: flex; align-items: center; gap: 5px 8px; flex-wrap: wrap; min-width: 0; }
.check-label { display: inline-flex; align-items: center; gap: 4px; font-size: 11.5px; color: var(--ink-secondary); cursor: pointer; user-select: none; white-space: nowrap; }
.check-label:hover { color: var(--ink); }
.check-label input[type="checkbox"] { margin: 0; width: 13.5px; height: 13.5px; accent-color: var(--ink); cursor: pointer; flex-shrink: 0; }

.inspector-panel { position: relative; display: flex; flex-direction: column; flex: 1; min-height: 260px; flex-shrink: 1; }
@keyframes catalogProgressSlide {
  0% { transform: translateX(-100%); }
  100% { transform: translateX(320%); }
}
.catalog-loading-bar {
  position: relative; display: flex; align-items: center; justify-content: space-between; gap: 10px;
  padding: 5px 12px 7px; background: var(--warn-bg); border-bottom: 1px solid var(--warn-border);
  color: var(--warn-ink); font-size: 11.5px; font-weight: 500; flex-shrink: 0; overflow: hidden;
}
.catalog-loading-inner { display: flex; align-items: center; gap: 7px; min-width: 0; flex: 1; }
#catalogLoadingText { overflow: hidden; text-overflow: ellipsis; white-space: nowrap; min-width: 0; }
.catalog-progress-track {
  position: absolute; left: 0; right: 0; bottom: 0; height: 2px;
  background: var(--warn-border); overflow: hidden;
}
.catalog-progress-bar {
  display: block; width: 32%; height: 100%; background: var(--warn-ink);
  animation: catalogProgressSlide 1.1s cubic-bezier(0.4, 0, 0.2, 1) infinite;
}
.inspector-panel.is-catalog-loading .site-table tbody {
  opacity: 0.36; pointer-events: none; transition: opacity 0.12s ease;
}
.inspector-panel.is-catalog-loading .quick-actions,
.inspector-panel.is-catalog-loading #masterCheck,
.inspector-panel.is-catalog-loading #extMasterCheck {
  opacity: 0.45; pointer-events: none;
}
.inspector-panel.is-catalog-loading .seg-count { opacity: 0.55; }
.inspector-subview { display: flex; flex-direction: column; flex: 1; min-height: 0; overflow: hidden; }
.inspector-bar {
  padding: 7px 12px; display: flex; align-items: center; justify-content: space-between;
  gap: 10px; flex-wrap: wrap; border-bottom: 1px solid var(--border); flex-shrink: 0;
}
.inspector-bar-left { display: flex; align-items: center; gap: 8px; flex-wrap: wrap; min-width: 0; }
.view-switcher { background: var(--surface-subtle); border-color: var(--border-strong); }
.view-switcher .seg-btn.is-active { font-weight: 600; border-color: var(--border-strong); }
.segmented {
  display: inline-flex; align-items: center; padding: 2px; gap: 2px;
  background: var(--surface-subtle); border: 1px solid var(--border); border-radius: 4px; flex-wrap: wrap;
}
.seg-btn {
  display: inline-flex; align-items: center; gap: 5px; height: 24px; padding: 0 8px;
  font-family: inherit; font-size: 11.5px; color: var(--ink-secondary);
  background: transparent; border: 1px solid transparent; border-radius: 3px; cursor: pointer;
}
.seg-btn:hover { color: var(--ink); }
.seg-btn.is-active { color: var(--ink); font-weight: 500; background: var(--surface); border-color: var(--border); }
.seg-count { font-size: 11px; color: var(--ink-muted); }

.search-box { position: relative; display: flex; align-items: center; flex: 1; min-width: 230px; max-width: 430px; }
.search-box .search-icon { position: absolute; left: 8px; color: var(--ink-muted); pointer-events: none; }
#siteSearch, #extSearch { width: 100%; padding-left: 27px; padding-right: 46px; }
.search-clear {
  position: absolute; right: 26px; width: 18px; height: 18px; padding: 0;
  display: inline-flex; align-items: center; justify-content: center;
  background: transparent; border: none; color: var(--ink-muted); cursor: pointer; border-radius: 3px;
}
.search-clear:hover { color: var(--ink); background: var(--surface-subtle); }
.search-clear[hidden] { display: none; }
.kbd-badge {
  position: absolute; right: 6px; height: 18px; padding: 0 5px;
  display: inline-flex; align-items: center; font-size: 10.5px; color: var(--ink-muted);
  background: var(--surface-subtle); border: 1px solid var(--border); border-radius: 3px; pointer-events: none;
}
.toolbar-right { display: flex; align-items: center; gap: 10px; flex-wrap: wrap; }
.quick-actions { display: inline-flex; align-items: center; gap: 2px; flex-wrap: wrap; }
.quick-btn {
  padding: 2px 6px; height: 22px; font-family: inherit; font-size: 11.5px;
  color: var(--ink-secondary); background: transparent; border: 1px solid transparent; border-radius: 3px; cursor: pointer;
}
.quick-btn:hover { color: var(--ink); background: var(--surface-subtle); border-color: var(--border); }
.quick-sep { color: var(--border-strong); font-size: 11px; user-select: none; }

.table-scroll { width: 100%; flex: 1; min-height: 0; overflow-y: auto; overflow-x: hidden; }
@media (min-width: 769px) and (min-height: 640px) {
  html, body { height: 100vh; height: 100dvh; overflow: hidden; }
  .app-shell { height: 100vh; height: 100dvh; overflow: hidden; }
  .workspace { flex: 1; min-height: 0; overflow: hidden; }
  .inspector-panel { flex: 1; min-height: 0; overflow: hidden; }
  .table-scroll { flex: 1; min-height: 0; max-height: none; overflow-x: hidden; }
  .report-panel { max-height: 26vh; overflow-y: auto; flex-shrink: 0; }
}
@media (max-width: 768px), (max-height: 639px) {
  .table-scroll { max-height: 65vh; overflow-x: auto; }
  .site-table { min-width: 680px; }
}
@media (max-width: 640px) {
  .topbar .v-sep, .topbar .brand-caption { display: none; }
  .route-endpoint { flex: 1 1 100%; }
  #sourceBrowser, #targetBrowser, #zenProfile { flex: 1 1 auto; max-width: none; min-width: 0; }
  .status-badge { margin-left: 0; max-width: 100%; }
}
.site-table { width: 100%; max-width: 100%; border-collapse: collapse; table-layout: fixed; }
.site-table th {
  position: sticky; top: 0; z-index: 5; height: 30px; padding: 0 10px;
  background: var(--surface-subtle); border-bottom: 1px solid var(--border);
  box-shadow: inset 0 -1px 0 var(--border);
  font-size: 11px; font-weight: 500; color: var(--ink-muted); text-align: left;
  white-space: nowrap; overflow: hidden; text-overflow: ellipsis; user-select: none;
}
.site-table td {
  padding: 6px 10px; border-bottom: 1px solid var(--border); vertical-align: middle;
  font-size: 12px; overflow: hidden; text-overflow: ellipsis;
}
.col-check { width: 36px; text-align: center !important; padding-left: 8px !important; padding-right: 4px !important; }
.col-domain { width: 26%; }
.col-signal { width: auto; }
.col-cookies { width: 164px; text-align: right !important; }
.col-ls { width: 114px; text-align: right !important; }
.col-ext-storage { width: 152px; text-align: right !important; }
.col-ext-idb { width: 128px; text-align: right !important; }
.col-zen { width: 188px; }

.site-row { cursor: pointer; transition: background-color 0.08s ease; }
.site-row:hover { background: var(--surface-hover); }
.site-row.is-selected { background: var(--surface-selected); }
.site-row.is-disabled-row { opacity: 0.58; }
.site-row input[type="checkbox"], #masterCheck, #extMasterCheck {
  margin: 0; width: 13.5px; height: 13.5px; accent-color: var(--ink); cursor: pointer; vertical-align: middle;
}

.domain-cell { display: flex; align-items: center; gap: 6px; width: 100%; min-width: 0; overflow: hidden; }
.disclose-btn {
  width: 19px; height: 19px; padding: 0; display: inline-flex; align-items: center; justify-content: center;
  background: transparent; border: 1px solid transparent; border-radius: 3px; color: var(--ink-muted); cursor: pointer; flex-shrink: 0;
}
.disclose-btn:hover { color: var(--ink); background: var(--surface-subtle); border-color: var(--border); }
.disclose-btn .svg-xs { transition: transform 0.12s ease; }
.disclose-btn.is-open .svg-xs { transform: rotate(90deg); }
.domain-name { font-weight: 500; color: var(--ink); flex: 0 0 auto; max-width: calc(100% - 26px); overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
.domain-cell.has-sso .domain-name { max-width: 68%; }
.sso-tag { flex: 0 1 auto; min-width: 0; overflow: hidden; text-overflow: ellipsis; }
.sso-tag-txt { overflow: hidden; text-overflow: ellipsis; white-space: nowrap; min-width: 0; display: block; }

.signal-cell { display: flex; align-items: center; gap: 6px; width: 100%; min-width: 0; overflow: hidden; }
.micro-tag {
  display: inline-flex; align-items: center; gap: 5px; height: 18px; padding: 0 6px;
  font-size: 10.5px; border-radius: 3px; border: 1px solid var(--border);
  background: var(--surface-subtle); color: var(--ink-secondary); white-space: nowrap;
  flex-shrink: 0; max-width: 100%; overflow: hidden; text-overflow: ellipsis;
}
.micro-tag.is-auth { background: var(--tag-auth-bg); border-color: var(--tag-auth-border); color: var(--ink); font-weight: 500; }
.micro-tag.is-muted { color: var(--ink-muted); }
.signal-keys {
  display: block; flex: 1 1 0%; width: 0; min-width: 0; color: var(--ink-muted); font-size: 11px;
  overflow: hidden; text-overflow: ellipsis; white-space: nowrap;
}

.num-cell { width: 100%; white-space: nowrap; overflow: hidden; text-overflow: ellipsis; text-align: right; }
.cell-primary { color: var(--ink); font-weight: 500; }
.cell-sub { color: var(--ink-muted); font-size: 11px; margin-left: 4px; }
.zen-meta { display: flex; align-items: center; justify-content: space-between; gap: 6px; width: 100%; min-width: 0; overflow: hidden; }
.zen-meta .micro-tag { flex-shrink: 1; min-width: 0; }
.zen-badge-txt { overflow: hidden; text-overflow: ellipsis; white-space: nowrap; min-width: 0; }
.time-text { color: var(--ink-muted); font-size: 11px; white-space: nowrap; flex-shrink: 0; }

.detail-row td { padding: 0; background: var(--surface-subtle); border-bottom: 1px solid var(--border); overflow: hidden; }
.detail-grid { width: 100%; max-width: 100%; padding: 10px 16px 12px 42px; display: grid; grid-template-columns: repeat(3, minmax(0, 1fr)); gap: 12px; overflow: hidden; }
@media (max-width: 900px) { .detail-grid { grid-template-columns: 1fr; padding-left: 14px; } }
.detail-block { background: var(--surface); border: 1px solid var(--border); border-radius: 4px; padding: 8px 10px; min-width: 0; overflow: hidden; }
.detail-head { display: flex; align-items: center; justify-content: space-between; margin-bottom: 6px; font-size: 11px; font-weight: 500; color: var(--ink-muted); }
.chip-list { display: flex; flex-wrap: wrap; gap: 4px; max-height: 110px; overflow-y: auto; overflow-x: hidden; min-width: 0; }
.key-chip {
  display: inline-block; max-width: 100%; padding: 1px 6px; font-size: 11px;
  color: var(--ink-secondary); background: var(--surface-subtle); border: 1px solid var(--border);
  border-radius: 3px; overflow-wrap: anywhere; word-break: break-all; white-space: normal;
}
.key-chip.is-auth { color: var(--ink); font-weight: 500; background: var(--tag-auth-bg); border-color: var(--tag-auth-border); }
.detail-note { margin-top: 6px; font-size: 11px; color: var(--warn-ink); }
.empty-state { padding: 38px 16px; text-align: center; color: var(--ink-muted); font-size: 12px; }

.report-panel { background: var(--surface); border: 1px solid var(--border-strong); border-radius: 6px; overflow: hidden; }
.report-panel[hidden] { display: none; }
.report-header {
  padding: 8px 12px; background: var(--surface-subtle); border-bottom: 1px solid var(--border);
  display: flex; align-items: center; justify-content: space-between; gap: 10px;
}
.report-body { padding: 10px 12px; display: flex; flex-direction: column; gap: 10px; }
.metrics-strip { display: grid; grid-template-columns: repeat(auto-fit, minmax(140px, 1fr)); gap: 8px; }
.metric-box { padding: 6px 9px; border: 1px solid var(--border); border-radius: 4px; background: var(--surface-subtle); }
.metric-label { font-size: 11px; color: var(--ink-muted); }
.metric-val { margin-top: 2px; font-size: 13px; font-weight: 600; color: var(--ink); }

.command-bar { position: sticky; bottom: 0; z-index: 35; background: var(--surface); border-top: 1px solid var(--border); flex-shrink: 0; }
.command-inner {
  max-width: 1360px; margin: 0 auto; padding: 8px 18px;
  display: flex; align-items: center; justify-content: space-between; gap: 10px; flex-wrap: wrap;
}
@media (max-width: 1140px) { .summary-hint { display: none; } }
.summary-cluster { display: flex; align-items: center; gap: 10px; flex-wrap: wrap; }
.summary-text { font-size: 12.5px; color: var(--ink); }
.summary-hint { font-size: 11px; color: var(--ink-muted); }
.action-cluster { display: flex; align-items: center; gap: 8px; flex-wrap: wrap; }

@keyframes spin { to { transform: rotate(360deg); } }
.spinner {
  width: 11.5px; height: 11.5px; border: 1.5px solid currentColor; border-right-color: transparent;
  border-radius: 50%; display: inline-block; animation: spin 0.65s linear infinite;
}
.spinner[hidden] { display: none; }
</style>
</head>
<body>
<div class="app-shell">
  <header class="topbar">
    <div class="topbar-inner">
      <div class="brand-group">
        <span class="brand-title mono">browser-sessions</span>
        <span class="version-tag mono">v__TOOL_VERSION__</span>
        <span class="v-sep" aria-hidden="true"></span>
        <span class="brand-caption">Chromium ↔ Firefox 全向登录会话 · 拓展与配置一键互导工作台</span>
      </div>
      <div class="topbar-controls">
        <button type="button" class="btn" id="refreshBtn">
          <svg class="svg-icon" viewBox="0 0 16 16" aria-hidden="true">
            <path d="M13.5 8a5.5 5.5 0 1 1-1.45-3.72"/><path d="M13.5 2.5v2.75h-2.75"/>
          </svg>
          <span id="refreshBtnLabel">刷新</span>
        </button>
        <button type="button" class="btn btn-icon" id="themeToggleBtn" title="切换明暗外观" aria-label="切换明暗外观">
          <svg class="svg-icon icon-sun" viewBox="0 0 16 16" aria-hidden="true">
            <circle cx="8" cy="8" r="2.8"/>
            <path d="M8 1.75v1.5M8 12.75v1.5M1.75 8h1.5M12.75 8h1.5M3.58 3.58l1.06 1.06M11.36 11.36l1.06 1.06M12.42 3.58l-1.06 1.06M4.64 11.36l-1.06 1.06"/>
          </svg>
          <svg class="svg-icon icon-moon" viewBox="0 0 16 16" aria-hidden="true">
            <path d="M13.2 10.1A5.5 5.5 0 0 1 5.9 2.8a5.5 5.5 0 1 0 7.3 7.3Z"/>
          </svg>
        </button>
      </div>
    </div>
  </header>

  <main class="workspace">
    <div class="notice-bar" id="noticeBar" role="status" hidden>
      <div class="notice-content">
        <span class="status-dot" id="noticeDot"></span>
        <span id="noticeText"></span>
      </div>
      <button type="button" class="btn btn-subtle" id="noticeCloseBtn">关闭</button>
    </div>

    <section class="panel" aria-label="来源配置与策略">
      <div class="workbench-row">
        <div class="browser-route-cluster">
          <label class="route-endpoint" for="sourceBrowser">
            <span class="strip-title">来源浏览器</span>
            <select id="sourceBrowser" aria-label="来源浏览器"><option value="">正在检测…</option></select>
          </label>
          <button type="button" class="btn swap-route-btn" id="swapBrowsersBtn" title="一键互换来源与目标浏览器">
            <svg class="svg-icon svg-xs" viewBox="0 0 16 16" aria-hidden="true">
              <path d="M2.5 5.5h11M10.5 2.5l3 3-3 3M13.5 10.5h-11M5.5 7.5l-3 3 3 3"/>
            </svg>
            <span>互换</span>
          </button>
          <label class="route-endpoint" for="targetBrowser">
            <span class="strip-title">目标浏览器</span>
            <select id="targetBrowser" aria-label="目标浏览器"><option value="">正在检测…</option></select>
          </label>
          <label class="route-endpoint" for="zenProfile">
            <span class="field-label">配置</span>
            <select id="zenProfile" aria-label="目标浏览器配置文件"><option value="">正在检测…</option></select>
          </label>
          <div class="status-badge" id="zenStatusBadge" role="status" aria-live="polite">
            <span class="spinner" id="zenStatusSpinner" hidden></span>
            <span class="status-dot" id="zenStatusDot"></span>
            <span id="zenStatusText">检测中</span>
          </div>
        </div>
      </div>

      <div class="workbench-row">
        <div class="source-profiles-cluster">
          <span class="strip-title">来源配置</span>
          <div class="profiles-list" id="profilesStrip"><span class="field-label">正在扫描配置…</span></div>
        </div>
        <div class="route-tools">
          <input type="file" id="bundleFileInput" accept=".json,.psb" hidden>
          <button type="button" class="btn btn-subtle" id="loadBundleBtn">
            <span class="spinner" id="spinBundle" hidden></span>
            <span id="loadBundleBtnLabel">加载会话文件…</span>
          </button>
          <button type="button" class="btn btn-subtle" id="clearBundleBtn" hidden>切回本地浏览器</button>
          <button type="button" class="btn btn-subtle" id="toggleMappingBtn" aria-expanded="false">映射详情</button>
        </div>
      </div>

      <div class="mapping-drawer" id="mappingDrawer" hidden>
        <table class="mapping-table">
          <thead>
            <tr><th>来源配置</th><th>关联 Spaces</th><th>Cookie 记录</th><th>Local Storage</th><th>目标容器</th><th>映射依据</th></tr>
          </thead>
          <tbody id="mappingTableBody"></tbody>
        </table>
      </div>

      <div class="workbench-row">
        <div class="options-wrap">
          <label class="field-inline" for="conflictPolicy">
            <span class="field-label">写入策略</span>
            <select id="conflictPolicy">
              <option value="overwrite" selected>整站原子覆盖 (推荐)</option>
              <option value="newer">按站点活跃时间较新时替换</option>
              <option value="skip">仅补充缺失键 (保留目标已有项)</option>
            </select>
          </label>
          <label class="check-label" title="同步站点 Local Storage 与 Firebase Auth IndexedDB">
            <input type="checkbox" id="includeLocalStorage" checked>
            <span>同步 LS &amp; IDB</span>
          </label>
          <label class="check-label" title="一键同步所选浏览器拓展及本地配置 (storage.local / sync / IndexedDB 脚本与样式)">
            <input type="checkbox" id="includeExtensions" checked>
            <span>同步拓展与配置</span>
          </label>
          <label class="check-label" title="剥离绑定旧浏览器指纹的瞬态反爬 Cookie (防 403)">
            <input type="checkbox" id="stripWafCookies" checked>
            <span>剥离 WAF</span>
          </label>
          <label class="check-label" title="自动联动一级 SSO 关联主域">
            <input type="checkbox" id="autoLinkSso" checked>
            <span>SSO 联动</span>
          </label>
          <label class="check-label" title="包含 24 小时内有效会话 Cookie">
            <input type="checkbox" id="includeSession" checked>
            <span>会话 Cookie</span>
          </label>
          <label class="check-label" title="往返转换 CHIPS 分区 Cookie">
            <input type="checkbox" id="convertPartitioned" checked>
            <span>CHIPS 分区</span>
          </label>
          <label class="check-label" title="导入或回滚前自动优雅关闭并在完成后重启目标浏览器">
            <input type="checkbox" id="autoQuitZen" checked>
            <span id="autoQuitLabel">自动重启目标浏览器</span>
          </label>
        </div>
      </div>
    </section>

    <section class="panel inspector-panel" id="inspectorPanel" aria-label="站点与拓展筛选列表" aria-busy="false">
      <div class="inspector-bar">
        <div class="inspector-bar-left">
          <div class="segmented view-switcher" id="viewModeTabs" role="tablist">
            <button type="button" class="seg-btn is-active" data-view="sites"><span>站点会话</span><span class="seg-count mono" id="viewSiteCount">0</span></button>
            <button type="button" class="seg-btn" data-view="extensions"><span>拓展与配置</span><span class="seg-count mono" id="viewExtCount">0</span></button>
          </div>
          <span class="v-sep" aria-hidden="true"></span>
          <div class="segmented" id="filterTabs" role="tablist">
            <button type="button" class="seg-btn is-active" data-tab="all"><span>全部</span><span class="seg-count mono" id="cnt-all">0</span></button>
            <button type="button" class="seg-btn" data-tab="auth"><span>登录凭证</span><span class="seg-count mono" id="cnt-auth">0</span></button>
            <button type="button" class="seg-btn" data-tab="ls"><span>Local Storage</span><span class="seg-count mono" id="cnt-ls">0</span></button>
            <button type="button" class="seg-btn" data-tab="missing"><span id="missingTabLabel">目标未收录</span><span class="seg-count mono" id="cnt-missing">0</span></button>
            <button type="button" class="seg-btn" data-tab="selected"><span>已选</span><span class="seg-count mono" id="cnt-selected">0</span></button>
          </div>
          <div class="segmented" id="extFilterTabs" role="tablist" hidden>
            <button type="button" class="seg-btn is-active" data-ext-tab="all"><span>全部</span><span class="seg-count mono" id="ecnt-all">0</span></button>
            <button type="button" class="seg-btn" data-ext-tab="enabled"><span>已启用</span><span class="seg-count mono" id="ecnt-enabled">0</span></button>
            <button type="button" class="seg-btn" data-ext-tab="disabled"><span>未开启</span><span class="seg-count mono" id="ecnt-disabled">0</span></button>
            <button type="button" class="seg-btn" data-ext-tab="cfg"><span>含配置</span><span class="seg-count mono" id="ecnt-cfg">0</span></button>
            <button type="button" class="seg-btn" data-ext-tab="missing"><span id="extMissingTabLabel">目标未安装</span><span class="seg-count mono" id="ecnt-missing">0</span></button>
            <button type="button" class="seg-btn" data-ext-tab="selected"><span>已选</span><span class="seg-count mono" id="ecnt-selected">0</span></button>
          </div>
        </div>
        <label class="check-label" id="hideTrackersWrap">
          <input type="checkbox" id="hideTrackers" checked>
          <span>隐藏纯追踪域 (<span class="mono" id="trackerCountLabel">0</span>)</span>
        </label>
        <label class="check-label" id="installMissingExtWrap" hidden>
          <input type="checkbox" id="installMissingExt" checked>
          <span>自动安装目标缺失拓展</span>
        </label>
      </div>

      <div class="catalog-loading-bar" id="catalogLoadingBar" role="status" aria-live="polite" hidden>
        <div class="catalog-loading-inner">
          <span class="spinner"></span>
          <span id="catalogLoadingText">正在同步站点与拓展目录…</span>
        </div>
        <div class="catalog-progress-track" aria-hidden="true"><span class="catalog-progress-bar"></span></div>
      </div>

      <div class="inspector-subview" id="sitesInspectorWrap">
        <div class="inspector-bar">
          <div class="search-box">
            <svg class="svg-icon search-icon" viewBox="0 0 16 16" aria-hidden="true">
              <circle cx="7" cy="7" r="4.6"/><path d="M10.4 10.4L14 14"/>
            </svg>
            <input type="text" id="siteSearch" placeholder="搜索域名、子域、Cookie 或 Local Storage 键名…" autocomplete="off">
            <button type="button" class="search-clear" id="searchClearBtn" title="清空" hidden>
              <svg class="svg-icon svg-xs" viewBox="0 0 16 16"><path d="M4 4l8 8M12 4l-8 8"/></svg>
            </button>
            <span class="kbd-badge mono">/</span>
          </div>

          <div class="toolbar-right">
            <div class="quick-actions">
              <button type="button" class="quick-btn" data-preset="auth">仅选登录凭证</button>
              <span class="quick-sep">·</span>
              <button type="button" class="quick-btn" data-preset="ls">仅选含 LS</button>
              <span class="quick-sep">·</span>
              <button type="button" class="quick-btn" data-preset="missing">仅选缺失站点</button>
              <span class="quick-sep">·</span>
              <button type="button" class="quick-btn" id="btnSelectVis">全选当前</button>
              <span class="quick-sep">·</span>
              <button type="button" class="quick-btn" id="btnInvertVis">反选</button>
              <span class="quick-sep">·</span>
              <button type="button" class="quick-btn" data-preset="none">清空</button>
            </div>
            <select id="siteSort" aria-label="排序方式">
              <option value="recommended" selected>排序: 登录凭证优先</option>
              <option value="recent">排序: 最近活跃</option>
              <option value="count">排序: Cookie 数量</option>
              <option value="ls">排序: Local Storage 键数</option>
              <option value="alpha">排序: 域名 A → Z</option>
            </select>
          </div>
        </div>

        <div class="table-scroll">
          <table class="site-table">
            <colgroup>
              <col class="col-check">
              <col class="col-domain">
              <col class="col-signal">
              <col class="col-cookies">
              <col class="col-ls">
              <col class="col-zen">
            </colgroup>
            <thead>
              <tr>
                <th class="col-check"><input type="checkbox" id="masterCheck" title="全选或取消当前列表"></th>
                <th class="col-domain">站点主域名</th>
                <th class="col-signal">凭证特征</th>
                <th class="col-cookies">Cookies</th>
                <th class="col-ls">Local Storage</th>
                <th class="col-zen" id="targetColHeader">目标状态 / 活跃</th>
              </tr>
            </thead>
            <tbody id="sitesBody">
              <tr><td colspan="6" class="empty-state">正在读取本地存储目录…</td></tr>
            </tbody>
          </table>
        </div>
      </div>

      <div class="inspector-subview" id="extsInspectorWrap" hidden>
        <div class="inspector-bar">
          <div class="search-box">
            <svg class="svg-icon search-icon" viewBox="0 0 16 16" aria-hidden="true">
              <circle cx="7" cy="7" r="4.6"/><path d="M10.4 10.4L14 14"/>
            </svg>
            <input type="text" id="extSearch" placeholder="搜索拓展名称、ID、AMO 标识或配置键名…" autocomplete="off">
            <button type="button" class="search-clear" id="extSearchClearBtn" title="清空" hidden>
              <svg class="svg-icon svg-xs" viewBox="0 0 16 16"><path d="M4 4l8 8M12 4l-8 8"/></svg>
            </button>
            <span class="kbd-badge mono">/</span>
          </div>

          <div class="toolbar-right">
            <div class="quick-actions">
              <button type="button" class="quick-btn" data-ext-preset="all_mig" title="勾选全部可迁移拓展（未开启拓展迁移后自动保持未开启状态）">全选可迁移</button>
              <span class="quick-sep">·</span>
              <button type="button" class="quick-btn" data-ext-preset="enabled">仅选已启用</button>
              <span class="quick-sep">·</span>
              <button type="button" class="quick-btn" data-ext-preset="disabled">仅选未开启</button>
              <span class="quick-sep">·</span>
              <button type="button" class="quick-btn" data-ext-preset="cfg">仅选含配置</button>
              <span class="quick-sep">·</span>
              <button type="button" class="quick-btn" data-ext-preset="missing">仅选未装</button>
              <span class="quick-sep">·</span>
              <button type="button" class="quick-btn" id="btnExtSelectVis">全选当前</button>
              <span class="quick-sep">·</span>
              <button type="button" class="quick-btn" id="btnExtInvertVis">反选</button>
              <span class="quick-sep">·</span>
              <button type="button" class="quick-btn" data-ext-preset="none">清空</button>
            </div>
            <select id="extSort" aria-label="拓展排序方式">
              <option value="recommended" selected>排序: 含配置与启用优先</option>
              <option value="config">排序: 配置项数量</option>
              <option value="idb">排序: 脚本 / 样式数量</option>
              <option value="alpha">排序: 名称 A → Z</option>
            </select>
          </div>
        </div>

        <div class="table-scroll">
          <table class="site-table">
            <colgroup>
              <col class="col-check">
              <col class="col-domain">
              <col class="col-signal">
              <col class="col-ext-storage">
              <col class="col-ext-idb">
              <col class="col-zen">
            </colgroup>
            <thead>
              <tr>
                <th class="col-check"><input type="checkbox" id="extMasterCheck" title="全选或取消当前拓展列表"></th>
                <th class="col-domain">拓展名称与版本</th>
                <th class="col-signal">跨内核安装方案与配置采样</th>
                <th class="col-ext-storage">Storage 配置</th>
                <th class="col-ext-idb">IndexedDB 脚本/样式</th>
                <th class="col-zen" id="extTargetColHeader">目标状态 / 来源</th>
              </tr>
            </thead>
            <tbody id="extsBody">
              <tr><td colspan="6" class="empty-state">正在读取本地拓展与配置…</td></tr>
            </tbody>
          </table>
        </div>
      </div>
    </section>

    <section class="report-panel" id="reportPanel" hidden>
      <div class="report-header">
        <strong id="reportTitle">执行报告</strong>
        <div style="display:flex;align-items:center;gap:6px;">
          <button type="button" class="btn btn-subtle" id="openExtGuideBtn" hidden>打开待装拓展引导页</button>
          <button type="button" class="btn btn-subtle" id="openTargetBtn" hidden>
            <span class="spinner" id="spinOpenTgt" hidden></span>
            <span id="openTargetBtnLabel">启动目标浏览器</span>
          </button>
          <button type="button" class="btn btn-subtle" id="closeReportBtn">收起</button>
        </div>
      </div>
      <div class="report-body" id="reportBody"></div>
    </section>
  </main>

  <footer class="command-bar">
    <div class="command-inner">
      <div class="summary-cluster">
        <span class="summary-text mono" id="selectionSummary">已选 0 / 0 站点</span>
        <span class="summary-hint">按住 Shift 点击行可区间连选</span>
      </div>
      <div class="action-cluster">
        <button type="button" class="btn" id="btnRollback">
          <span class="spinner" id="spinRb" hidden></span>
          <span id="btnRollbackLabel">回滚上次备份</span>
        </button>
        <button type="button" class="btn" id="btnExport" title="点击导出明文 .json 便携包；按住 Shift 点击可设口令导出加密 .psb 会话包">
          <span class="spinner" id="spinExp" hidden></span>
          <span id="btnExportLabel">导出所选 (.json)</span>
        </button>
        <button type="button" class="btn" id="btnDryRun">
          <span class="spinner" id="spinDry" hidden></span>
          <span id="btnDryRunLabel">模拟预演</span>
        </button>
        <button type="button" class="btn btn-primary" id="btnImport">
          <span class="spinner" id="spinImp" hidden></span>
          <span id="btnImportLabel">备份并一键导入</span>
        </button>
      </div>
    </div>
  </footer>
</div>

<script>
let TOKEN = __CSRF_TOKEN__;
const PRELOADED = window.__ARC2ZEN_PREVIEW_DATA__ || null;

const LAST_ROUTE_STORAGE_KEY = "bs_last_browser_route_v1";
const WORKBENCH_PREFS_STORAGE_KEY = "bs_workbench_prefs_v1";
const STRATEGY_TOGGLE_IDS = [
  "includeLocalStorage",
  "includeExtensions",
  "stripWafCookies",
  "autoLinkSso",
  "includeSession",
  "convertPartitioned",
  "autoQuitZen",
  "hideTrackers",
  "installMissingExt"
];

function readWorkbenchPrefs() {
  try {
    const raw = localStorage.getItem(WORKBENCH_PREFS_STORAGE_KEY);
    if (!raw) return {};
    const parsed = JSON.parse(raw);
    return (parsed && typeof parsed === "object") ? parsed : {};
  } catch (e) {
    return {};
  }
}

function writeWorkbenchPrefs(mutator) {
  try {
    const cur = readWorkbenchPrefs();
    mutator(cur);
    localStorage.setItem(WORKBENCH_PREFS_STORAGE_KEY, JSON.stringify(cur));
  } catch (e) {}
}

function saveWorkbenchControlsToPrefs() {
  writeWorkbenchPrefs(function(p) {
    const cpEl = document.getElementById("conflictPolicy");
    if (cpEl && cpEl.value) p.conflict_policy = cpEl.value;
    const tMap = (p.toggles && typeof p.toggles === "object") ? p.toggles : {};
    STRATEGY_TOGGLE_IDS.forEach(function(id) {
      const el = document.getElementById(id);
      if (el) tMap[id] = Boolean(el.checked);
    });
    p.toggles = tMap;
  });
}

function saveWorkbenchViewToPrefs(viewName) {
  writeWorkbenchPrefs(function(p) {
    p.active_view = (viewName === "extensions") ? "extensions" : "sites";
  });
}

function getSavedTargetProfileForBrowser(targetId) {
  if (!isPersistableBrowserId(targetId)) return "";
  const p = readWorkbenchPrefs();
  const m = p.target_profiles;
  return (m && typeof m === "object" && typeof m[targetId] === "string") ? m[targetId] : "";
}

function saveTargetProfileForBrowser(targetId, profPath) {
  if (!isPersistableBrowserId(targetId) || !profPath) return;
  writeWorkbenchPrefs(function(p) {
    if (!p.target_profiles || typeof p.target_profiles !== "object") p.target_profiles = {};
    p.target_profiles[targetId] = String(profPath);
  });
}

function getSavedUncheckedSourceProfiles(sourceId) {
  if (!isPersistableBrowserId(sourceId)) return [];
  const p = readWorkbenchPrefs();
  const m = p.unchecked_source_profiles;
  if (!m || typeof m !== "object" || !Array.isArray(m[sourceId])) return [];
  return m[sourceId].filter(function(x) { return typeof x === "string" && x.length > 0; });
}

function saveUncheckedSourceProfilesFromDom(sourceId) {
  if (!isPersistableBrowserId(sourceId)) return;
  const allBoxes = Array.from(document.querySelectorAll(".profCheck"));
  if (!allBoxes.length) return;
  const unchecked = allBoxes.filter(function(el) { return !el.checked; }).map(function(el) { return el.value; });
  writeWorkbenchPrefs(function(p) {
    if (!p.unchecked_source_profiles || typeof p.unchecked_source_profiles !== "object") {
      p.unchecked_source_profiles = {};
    }
    if (unchecked.length > 0 && unchecked.length < allBoxes.length) {
      p.unchecked_source_profiles[sourceId] = unchecked;
    } else {
      delete p.unchecked_source_profiles[sourceId];
    }
  });
}

function cleanOptionDisplayName(rawText) {
  return String(rawText || "").replace(/\s*\(当前浏览器\)\s*$/, "").trim();
}

function isPersistableBrowserId(id) {
  if (typeof id !== "string") return false;
  const s = id.trim();
  return s.length > 0 && s !== "__bundle__" && s.indexOf("/") === -1 && s.indexOf("\\") === -1;
}

function readSavedBrowserRoute() {
  try {
    const raw = localStorage.getItem(LAST_ROUTE_STORAGE_KEY);
    if (!raw) return { source: "", target: "", source_name: "", target_name: "" };
    const parsed = JSON.parse(raw);
    if (!parsed || typeof parsed !== "object") {
      return { source: "", target: "", source_name: "", target_name: "" };
    }
    const src = isPersistableBrowserId(parsed.source) ? parsed.source.trim() : "";
    const rawTgt = isPersistableBrowserId(parsed.target) ? parsed.target.trim() : "";
    const tgt = (rawTgt && rawTgt === src) ? "" : rawTgt;
    const srcName = (src && typeof parsed.source_name === "string") ? cleanOptionDisplayName(parsed.source_name) : "";
    const tgtName = (tgt && typeof parsed.target_name === "string") ? cleanOptionDisplayName(parsed.target_name) : "";
    return { source: src, target: tgt, source_name: srcName, target_name: tgtName };
  } catch (e) {
    return { source: "", target: "", source_name: "", target_name: "" };
  }
}

const initialSavedRoute = readSavedBrowserRoute();

let allSites = [];
let allExtensions = [];
let loadedBundleData = null;
let loadedBundleName = "";
let currentSourceId = "";
let lastLocalSourceId = initialSavedRoute.source;
let currentTargetId = "";
let desiredSourceId = initialSavedRoute.source;
let desiredTargetId = initialSavedRoute.target;
let currentSourceName = initialSavedRoute.source_name || "Chromium";
let currentTargetName = initialSavedRoute.target_name || "Firefox";
let currentViewerId = "";
let currentTargetRunning = false;
let catalogOpSeq = 0;
let scanReqSeq = 0;
let sitesReqSeq = 0;
let extsReqSeq = 0;
let catalogLoading = false;
let catalogLoadingLocksProfiles = false;
let catalogLoadingTextVal = "";
let catalogLoadingBadgeText = "";
let targetStatusState = "unknown";
let targetStatusMessage = "检测中";
let targetStatusTitle = "检测中";
const CLIENT_BROWSER_HINT = (function() {
  try {
    const brands = (navigator.userAgentData && Array.isArray(navigator.userAgentData.brands))
      ? navigator.userAgentData.brands.map(function(b) { return b.brand || ""; }).join(",")
      : "";
    const braveTag = (navigator.brave ? " Brave" : "");
    return (brands + braveTag).trim();
  } catch (e) {
    return "";
  }
})();
let selectedDomains = new Set();
let expandedDomains = new Set();
let activeView = "sites";
let activeTab = "all";
let visibleList = [];
let lastClickedIdx = -1;
let initializedSelection = false;
let selectedExtIds = new Set();
let expandedExtIds = new Set();
let activeExtTab = "all";
let visibleExtList = [];
let lastClickedExtIdx = -1;
let initializedExtSelection = false;
let busy = false;
let activeBusyMode = "none";
let rollbackArmed = false;
let rollbackTimer = null;
let refreshFeedbackTimer = null;
let refreshJustDone = false;

function esc(s) {
  return String(s == null ? "" : s).replace(/[&<>"']/g, function(c) {
    return {"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"}[c];
  });
}

function showNotice(kind, text) {
  const bar = document.getElementById("noticeBar");
  const dot = document.getElementById("noticeDot");
  const msg = document.getElementById("noticeText");
  if (!text) { bar.hidden = true; return; }
  bar.hidden = false;
  bar.className = "notice-bar" + (kind ? " is-" + kind : "");
  dot.className = "status-dot" + (kind === "ok" ? " is-ok" : kind === "warn" ? " is-warn" : kind === "error" ? " is-danger" : "");
  msg.textContent = text;
}

function formatRelTime(ms) {
  if (!ms || ms <= 0) return "—";
  const sec = Math.max(0, Math.floor((Date.now() - ms) / 1000));
  if (sec < 90) return "刚刚";
  if (sec < 3600) return Math.floor(sec / 60) + "m 前";
  if (sec < 86400) return Math.floor(sec / 3600) + "h 前";
  if (sec < 86400 * 30) return Math.floor(sec / 86400) + "d 前";
  const d = new Date(ms);
  return d.getFullYear() + "-" + String(d.getMonth() + 1).padStart(2, "0") + "-" + String(d.getDate()).padStart(2, "0");
}

async function refreshCsrfTokenFromSameOrigin() {
  try {
    const pageRes = await fetch("/", { method: "GET", cache: "no-store" });
    if (!pageRes || !pageRes.ok) return false;
    const htmlTxt = await pageRes.text();
    const m = /(?:const|let)\s+TOKEN\s*=\s*("[^"]+")/.exec(htmlTxt || "");
    if (!m) return false;
    const nextTok = JSON.parse(m[1]);
    if (typeof nextTok === "string" && nextTok.length > 0 && nextTok !== TOKEN) {
      TOKEN = nextTok;
      return true;
    }
  } catch (e) {}
  return false;
}

async function api(path, payload, _retriedCsrf) {
  if (PRELOADED) {
    if (path === "/api/scan") return PRELOADED.scan;
    if (path === "/api/sites") return PRELOADED.sites;
    if (path === "/api/extensions") return PRELOADED.extensions || { extensions: [] };
    if (path === "/api/import") return PRELOADED.report;
    if (path === "/api/export") return { bundle: PRELOADED.bundle || { format: "browser-sessions-bundle", version: 1, profiles: [] }, filename: "preview-export.json" };
    if (path === "/api/rollback") return { restored_from: "backup-20261218-preview", target_relaunched: false };
    if (path === "/api/open_target") return { browser_name: currentTargetName, launched: true };
    if (path === "/api/decode_bundle") return { bundle: PRELOADED.bundle || { format: "browser-sessions-bundle", version: 1, profiles: [] } };
    if (path === "/api/job_status") return { status: "not_found" };
  }
  const hdrs = { "Content-Type": "application/json", "X-Arc2Zen-Token": TOKEN };
  if (CLIENT_BROWSER_HINT) hdrs["X-Browser-Hint"] = CLIENT_BROWSER_HINT;
  const res = await fetch(path, {
    method: "POST",
    headers: hdrs,
    body: JSON.stringify(payload || {})
  });
  const rawText = await res.text();
  let data = {};
  if (rawText) {
    try {
      data = JSON.parse(rawText);
    } catch (e) {
      throw new Error("服务端响应异常 (HTTP " + res.status + ")");
    }
  }
  if (res.status === 403 && (!_retriedCsrf) && ((data && data.code === "csrf_expired") || (data && data.error === "Invalid CSRF token"))) {
    const refreshed = await refreshCsrfTokenFromSameOrigin();
    if (refreshed) {
      return await api(path, payload, true);
    }
    const csrfErr = new Error("本地工作台服务已热更新，请刷新当前页面 (Cmd+R / F5) 以同步新会话令牌。");
    csrfErr.code = "csrf_expired";
    csrfErr.status = 403;
    throw csrfErr;
  }
  if (!res.ok || (data && data.error)) {
    const apiErr = new Error((data && data.error) || ("HTTP " + res.status));
    if (data && data.code) apiErr.code = data.code;
    apiErr.status = res.status;
    throw apiErr;
  }
  return data;
}

function getCheckedProfiles() {
  return Array.from(document.querySelectorAll(".profCheck:checked")).map(function(el) { return el.value; });
}

function isSiteMissingOnTarget(s) {
  const incLS = document.getElementById("includeLocalStorage").checked;
  const noCk = (s.zen_existing_count || 0) === 0;
  const noLs = !incLS || ((s.zen_ls_key_count || 0) === 0 && !s.zen_idb_exists);
  return noCk && noLs;
}

function usableCountsForSite(s) {
  const incSess = document.getElementById("includeSession").checked;
  const incLS = document.getElementById("includeLocalStorage").checked;
  const stripWaf = document.getElementById("stripWafCookies").checked;
  const incPart = document.getElementById("convertPartitioned").checked;

  const orthoSum =
    (s.non_waf_unpart_persistent_count || 0) +
    (s.non_waf_unpart_session_count || 0) +
    (s.non_waf_part_persistent_count || 0) +
    (s.non_waf_part_session_count || 0) +
    (s.waf_unpart_persistent_count || 0) +
    (s.waf_unpart_session_count || 0) +
    (s.waf_part_persistent_count || 0) +
    (s.waf_part_session_count || 0);

  let persistent = 0;
  let session = 0;
  let strippedWaf = 0;
  if (orthoSum > 0 || (((s.persistent_count || 0) + (s.session_count || 0)) === 0)) {
    persistent =
      (s.non_waf_unpart_persistent_count || 0) +
      (incPart ? (s.non_waf_part_persistent_count || 0) : 0) +
      (stripWaf ? 0 : (s.waf_unpart_persistent_count || 0)) +
      ((!stripWaf && incPart) ? (s.waf_part_persistent_count || 0) : 0);
    session = incSess
      ? (
          (s.non_waf_unpart_session_count || 0) +
          (incPart ? (s.non_waf_part_session_count || 0) : 0) +
          (stripWaf ? 0 : (s.waf_unpart_session_count || 0)) +
          ((!stripWaf && incPart) ? (s.waf_part_session_count || 0) : 0)
        )
      : 0;
    if (stripWaf) {
      strippedWaf =
        (s.waf_unpart_persistent_count || 0) +
        (incPart ? (s.waf_part_persistent_count || 0) : 0) +
        (incSess ? ((s.waf_unpart_session_count || 0) + (incPart ? (s.waf_part_session_count || 0) : 0)) : 0);
    }
  } else {
    const rawPre = (s.persistent_count || 0) + (incSess ? (s.session_count || 0) : 0);
    let rawCk = rawPre;
    if (stripWaf) {
      strippedWaf = Math.min(rawPre, s.waf_cookie_count || 0);
      rawCk = Math.max(0, rawCk - strippedWaf);
    }
    persistent = Math.min(s.persistent_count || 0, rawCk);
    session = Math.max(0, rawCk - persistent);
  }
  const cookies = persistent + session;
  const ls = incLS ? (s.ls_key_count || 0) : 0;
  const idb = incLS ? ((s.idb_auth_keys || []).length) : 0;
  return { persistent: persistent, session: session, cookies: cookies, ls: ls, idb: idb, strippedWaf: strippedWaf, total: cookies + ls + idb };
}

function lookupBrowserLabelById(browserId, fallbackName) {
  if (!browserId) return fallbackName || "";
  if (browserId === "__bundle__") {
    return loadedBundleName ? ("会话包「" + loadedBundleName + "」") : "会话文件";
  }
  const ids = ["sourceBrowser", "targetBrowser"];
  for (let s = 0; s < ids.length; s++) {
    const el = document.getElementById(ids[s]);
    if (!el || !el.options) continue;
    for (let i = 0; i < el.options.length; i++) {
      if (el.options[i].value === browserId) {
        return cleanOptionDisplayName(el.options[i].textContent) || fallbackName || browserId;
      }
    }
  }
  return fallbackName || browserId;
}

function writeSavedBrowserRoute(sourceId, targetId, sourceName, targetName) {
  const prev = readSavedBrowserRoute();
  const src = isPersistableBrowserId(sourceId) ? sourceId.trim() : "";
  const rawTgt = isPersistableBrowserId(targetId) ? targetId.trim() : "";
  const tgt = (rawTgt && rawTgt === src) ? "" : rawTgt;
  if (!src && !tgt) return;
  const sName = src
    ? (cleanOptionDisplayName(sourceName) || (prev.source === src ? prev.source_name : "") || lookupBrowserLabelById(src, src))
    : "";
  const tName = tgt
    ? (cleanOptionDisplayName(targetName) || (prev.target === tgt ? prev.target_name : "") || lookupBrowserLabelById(tgt, tgt))
    : "";
  try {
    localStorage.setItem(LAST_ROUTE_STORAGE_KEY, JSON.stringify({
      source: src,
      target: tgt,
      source_name: sName,
      target_name: tName
    }));
  } catch (e) {}
}

function applyInitialSavedSelectPlaceholders() {
  const saved = readSavedBrowserRoute();
  if (saved.source) {
    const sEl = document.getElementById("sourceBrowser");
    if (sEl && (!sEl.options || sEl.options.length <= 1) && (!sEl.options || !sEl.options[0] || !sEl.options[0].value)) {
      const sLabel = saved.source_name || saved.source;
      sEl.innerHTML = '<option value="' + esc(saved.source) + '" selected>' + esc(sLabel) + '</option>';
      sEl.title = sLabel;
    }
  }
    if (saved.target) {
    const tEl = document.getElementById("targetBrowser");
    if (tEl && (!tEl.options || tEl.options.length <= 1) && (!tEl.options || !tEl.options[0] || !tEl.options[0].value)) {
      const tLabel = saved.target_name || saved.target;
      tEl.innerHTML = '<option value="' + esc(saved.target) + '" selected>' + esc(tLabel) + '</option>';
      tEl.title = tLabel;
    }
  }
}

function applyInitialSavedWorkbenchPrefs() {
  const p = readWorkbenchPrefs();
  if (p.conflict_policy && ["overwrite", "newer", "skip"].indexOf(p.conflict_policy) !== -1) {
    setSelectValueIfPresent("conflictPolicy", p.conflict_policy);
  }
  if (p.toggles && typeof p.toggles === "object") {
    STRATEGY_TOGGLE_IDS.forEach(function(id) {
      if (typeof p.toggles[id] === "boolean") {
        const el = document.getElementById(id);
        if (el) el.checked = p.toggles[id];
      }
    });
  }
  if (p.active_view === "extensions" || p.active_view === "sites") {
    setViewMode(p.active_view, true);
  }
}

function setSelectValueIfPresent(selectId, val) {
  if (!val) return false;
  const el = document.getElementById(selectId);
  if (!el || !el.options) return false;
  for (let i = 0; i < el.options.length; i++) {
    if (el.options[i].value === val) {
      el.value = val;
      return true;
    }
  }
  return false;
}

function syncTargetStatusBadge() {
  const spin = document.getElementById("zenStatusSpinner");
  const dot = document.getElementById("zenStatusDot");
  const stxt = document.getElementById("zenStatusText");
  const badgeEl = document.getElementById("zenStatusBadge");
  if (!stxt || !badgeEl) return;
  if (catalogLoading) {
    if (spin) spin.hidden = false;
    if (dot) dot.hidden = true;
    badgeEl.classList.add("is-updating");
    stxt.textContent = catalogLoadingBadgeText || "正在同步…";
    badgeEl.title = catalogLoadingTextVal || stxt.textContent;
    return;
  }
  if (spin) spin.hidden = true;
  if (dot) {
    dot.hidden = false;
    dot.className = "status-dot" + (
      targetStatusState === "warn" ? " is-warn" :
      targetStatusState === "ok" ? " is-ok" :
      targetStatusState === "error" ? " is-danger" : ""
    );
  }
  badgeEl.classList.remove("is-updating");
  stxt.textContent = targetStatusMessage || "检测中";
  badgeEl.title = targetStatusTitle || stxt.textContent;
}

function resetSitesCatalogToError(msg) {
  allSites = [];
  visibleList = [];
  lastClickedIdx = -1;
  selectedDomains.clear();
  ["trackerCountLabel", "viewSiteCount", "cnt-all", "cnt-auth", "cnt-ls", "cnt-missing", "cnt-selected"].forEach(function(id) {
    const el = document.getElementById(id);
    if (el) el.textContent = "0";
  });
  const master = document.getElementById("masterCheck");
  if (master) { master.checked = false; master.indeterminate = false; }
  const tbody = document.getElementById("sitesBody");
  if (tbody) tbody.innerHTML = '<tr><td colspan="6" class="empty-state">' + esc(msg) + '</td></tr>';
  updateSummaryBar();
}

function resetExtensionsCatalogToError(msg) {
  allExtensions = [];
  visibleExtList = [];
  lastClickedExtIdx = -1;
  selectedExtIds.clear();
  ["viewExtCount", "ecnt-all", "ecnt-cfg", "ecnt-missing", "ecnt-enabled", "ecnt-disabled", "ecnt-selected"].forEach(function(id) {
    const el = document.getElementById(id);
    if (el) el.textContent = "0";
  });
  const master = document.getElementById("extMasterCheck");
  if (master) { master.checked = false; master.indeterminate = false; }
  const tbody = document.getElementById("extsBody");
  if (tbody) tbody.innerHTML = '<tr><td colspan="6" class="empty-state">' + esc(msg) + '</td></tr>';
  updateSummaryBar();
}

function beginCatalogLoading(opSeq, opts) {
  const o = opts || {};
  if (refreshFeedbackTimer) {
    clearTimeout(refreshFeedbackTimer);
    refreshFeedbackTimer = null;
  }
  refreshJustDone = false;
  catalogLoading = true;
  catalogLoadingLocksProfiles = Boolean(o.lockProfiles);
  catalogLoadingTextVal = o.reason || "正在同步站点与拓展目录…";
  catalogLoadingBadgeText = o.badgeText || "正在同步…";
  if (o.dismissReport) {
    const rp = document.getElementById("reportPanel");
    if (rp) rp.hidden = true;
  }
  if (o.resetRollback) resetRollbackButton();
  if (o.clearExpanded) {
    expandedDomains.clear();
    expandedExtIds.clear();
  }
  if (o.resetProfilesStrip) {
    const strip = document.getElementById("profilesStrip");
    const mbody = document.getElementById("mappingTableBody");
    if (strip) strip.innerHTML = '<span class="field-label">' + esc(o.profilesPlaceholder || "正在读取来源配置…") + '</span>';
    if (mbody) mbody.innerHTML = "";
  }
  if (o.resetTargetProfiles) {
    const zSel = document.getElementById("zenProfile");
    if (zSel) {
      zSel.innerHTML = '<option value="" disabled selected>正在读取目标配置…</option>';
      zSel.title = "正在读取目标配置…";
    }
  }
  syncControlsState();
}

function endCatalogLoading(opSeq) {
  if (opSeq !== catalogOpSeq) return;
  catalogLoading = false;
  catalogLoadingLocksProfiles = false;
  catalogLoadingTextVal = "";
  catalogLoadingBadgeText = "";
  syncControlsState();
}

async function reloadProfileCatalogs() {
  const opSeq = ++catalogOpSeq;
  sitesReqSeq = opSeq;
  extsReqSeq = opSeq;
  beginCatalogLoading(opSeq, {
    reason: "正在按所选来源配置重新统计站点会话与拓展…",
    badgeText: "正在重算配置…",
    lockProfiles: false
  });
  try {
    await Promise.all([loadSitesCatalog(opSeq, true), loadExtensionsCatalog(opSeq, true)]);
  } finally {
    endCatalogLoading(opSeq);
  }
}

async function refreshAll(selectedZenPath, sourceOverride, targetOverride, opts) {
  const options = opts || {};
  const opSeq = ++catalogOpSeq;
  scanReqSeq = opSeq;
  sitesReqSeq = opSeq;
  extsReqSeq = opSeq;
  if (!options.keepNotice) showNotice("", "");
  beginCatalogLoading(opSeq, {
    reason: options.reason || "正在扫描浏览器配置与会话目录…",
    badgeText: options.badgeText || "正在扫描…",
    lockProfiles: true,
    dismissReport: Boolean(options.dismissReport),
    resetRollback: Boolean(options.resetRollback),
    clearExpanded: Boolean(options.clearExpanded),
    resetProfilesStrip: Boolean(options.resetProfilesStrip),
    profilesPlaceholder: options.profilesPlaceholder,
    resetTargetProfiles: Boolean(options.resetTargetProfiles)
  });
  try {
    const reqSource = sourceOverride !== undefined ? sourceOverride : (desiredSourceId || currentSourceId || null);
    const reqTarget = targetOverride !== undefined ? targetOverride : (desiredTargetId || currentTargetId || null);
    const effZenProf = selectedZenPath || getSavedTargetProfileForBrowser(reqTarget) || null;
    const scan = await api("/api/scan", {
      source_browser: loadedBundleData ? null : reqSource,
      target_browser: reqTarget,
      zen_profile: effZenProf,
      bundle_data: loadedBundleData,
      force_refresh: Boolean(options.forceRefresh)
    });
    if (opSeq !== catalogOpSeq) return false;

    currentViewerId = scan.viewer_browser_id || "";
    currentSourceId = scan.selected_source_id || "";
    if (!loadedBundleData && currentSourceId && currentSourceId !== "__bundle__") {
      lastLocalSourceId = currentSourceId;
    }
    currentTargetId = scan.selected_target_id || "";
    desiredSourceId = currentSourceId;
    desiredTargetId = currentTargetId;
    currentSourceName = scan.selected_source_name || "Chromium";
    currentTargetName = scan.selected_target_name || "Firefox";
    const persistSrcId = (!loadedBundleData && isPersistableBrowserId(currentSourceId))
      ? currentSourceId
      : ((isPersistableBrowserId(lastLocalSourceId) && lastLocalSourceId !== currentTargetId) ? lastLocalSourceId : "");
    const persistSrcName = (persistSrcId === currentSourceId)
      ? currentSourceName
      : lookupBrowserLabelById(persistSrcId, "");
    if (persistSrcId || isPersistableBrowserId(currentTargetId)) {
      writeSavedBrowserRoute(persistSrcId, currentTargetId, persistSrcName, currentTargetName);
    }

    function formatEndpointOptionLabel(item, viewerId) {
      return item.name + (viewerId && item.id === viewerId ? " (当前浏览器)" : "");
    }

    function syncSelectTitle(selEl) {
      if (!selEl) return;
      const opt = selEl.options && selEl.selectedIndex >= 0 ? selEl.options[selEl.selectedIndex] : null;
      selEl.title = opt ? (opt.textContent || "") : "";
    }

    function fillEndpointSelect(selEl, items, selectedVal, extraTop, viewerId) {
      selEl.innerHTML = "";
      if (extraTop) {
        const o = document.createElement("option");
        o.value = extraTop.id;
        o.textContent = extraTop.name;
        o.selected = (selectedVal === extraTop.id);
        selEl.appendChild(o);
      }
      const cr = (items || []).filter(function(x) { return x.engine !== "gecko"; });
      const gk = (items || []).filter(function(x) { return x.engine === "gecko"; });
      if (cr.length && gk.length) {
        const g1 = document.createElement("optgroup");
        g1.label = "Chromium 内核";
        cr.forEach(function(x) {
          const o = document.createElement("option");
          o.value = x.id; o.textContent = formatEndpointOptionLabel(x, viewerId);
          if (x.id === selectedVal) o.selected = true;
          g1.appendChild(o);
        });
        selEl.appendChild(g1);
        const g2 = document.createElement("optgroup");
        g2.label = "Firefox / Gecko 内核";
        gk.forEach(function(x) {
          const o = document.createElement("option");
          o.value = x.id; o.textContent = formatEndpointOptionLabel(x, viewerId);
          if (x.id === selectedVal) o.selected = true;
          g2.appendChild(o);
        });
        selEl.appendChild(g2);
      } else {
        (items || []).forEach(function(x) {
          const o = document.createElement("option");
          o.value = x.id; o.textContent = formatEndpointOptionLabel(x, viewerId);
          if (x.id === selectedVal) o.selected = true;
          selEl.appendChild(o);
        });
      }
      if (!selEl.options.length) {
        const emptyOpt = document.createElement("option");
        emptyOpt.value = "";
        emptyOpt.textContent = "未检测到浏览器";
        emptyOpt.disabled = true;
        emptyOpt.selected = true;
        selEl.appendChild(emptyOpt);
      }
      syncSelectTitle(selEl);
    }

    const bundleOpt = loadedBundleData ? { id: "__bundle__", name: "会话包: " + loadedBundleName } : null;
    fillEndpointSelect(document.getElementById("sourceBrowser"), scan.source_browsers, loadedBundleData ? "__bundle__" : currentSourceId, bundleOpt, currentViewerId);
    fillEndpointSelect(document.getElementById("targetBrowser"), scan.target_browsers, currentTargetId, null, currentViewerId);
    document.getElementById("clearBundleBtn").hidden = !loadedBundleData;

    const sel = document.getElementById("zenProfile");
    sel.innerHTML = "";
    (scan.zen_profiles || []).forEach(function(zp) {
      const opt = document.createElement("option");
      opt.value = zp.path;
      opt.textContent = zp.name + " · Schema v" + zp.schema_version + (zp.running ? " · 使用中" : "");
      if (zp.path === scan.selected_zen_path) opt.selected = true;
      sel.appendChild(opt);
    });
    if (!sel.options.length) {
      const pEmpty = document.createElement("option");
      pEmpty.value = "";
      pEmpty.textContent = "无可用配置";
      pEmpty.disabled = true;
      pEmpty.selected = true;
      sel.appendChild(pEmpty);
    }
    if (scan.selected_zen_path && isPersistableBrowserId(currentTargetId)) {
      saveTargetProfileForBrowser(currentTargetId, scan.selected_zen_path);
    }
    syncSelectTitle(sel);

    currentTargetRunning = Boolean(scan.zen_running);
    document.getElementById("autoQuitLabel").textContent = "自动重启 " + currentTargetName;
    document.getElementById("missingTabLabel").textContent = currentTargetName + " 未收录";
    document.getElementById("extMissingTabLabel").textContent = currentTargetName + " 未安装";
    document.getElementById("targetColHeader").textContent = currentTargetName + " 状态 / 活跃";
    document.getElementById("extTargetColHeader").textContent = currentTargetName + " 状态 / 来源";
    const openBtn = document.getElementById("openTargetBtn");
    const openLbl = document.getElementById("openTargetBtnLabel");
    if (openLbl && activeBusyMode !== "open_target") {
      openLbl.textContent = "启动 " + currentTargetName;
    }
    if (openBtn && currentTargetRunning) {
      openBtn.hidden = true;
    }

    if (scan.zen_running) {
      targetStatusState = "warn";
      targetStatusMessage = currentTargetName + ((currentViewerId && currentTargetId === currentViewerId) ? " 运行中 · 当前窗口" : " 运行中");
    } else {
      targetStatusState = "ok";
      targetStatusMessage = currentTargetName + " 已关闭";
    }
    targetStatusTitle = targetStatusMessage;

    const strip = document.getElementById("profilesStrip");
    const mbody = document.getElementById("mappingTableBody");
    strip.innerHTML = "";
    mbody.innerHTML = "";
    if (!(scan.rows && scan.rows.length)) {
      strip.innerHTML = '<span class="field-label">暂无可迁移配置</span>';
    }

    const scanRows = scan.rows || [];
    const savedUncheckedSet = new Set(
      (!loadedBundleData && isPersistableBrowserId(currentSourceId))
        ? getSavedUncheckedSourceProfiles(currentSourceId)
        : []
    );
    const remainingCheckedCount = scanRows.filter(function(r) { return !savedUncheckedSet.has(r.dir_name); }).length;
    const honorSavedUnchecked = savedUncheckedSet.size > 0 && remainingCheckedCount > 0;

    scanRows.forEach(function(r) {
      const cidLabel = r.user_context_id === 0 ? "Default #0" : (r.container_name + " #" + r.user_context_id);
      const lsCnt = r.ls_keys_count || 0;
      const initChecked = !(honorSavedUnchecked && savedUncheckedSet.has(r.dir_name));
      const lbl = document.createElement("label");
      lbl.className = "prof-chip" + (initChecked ? " is-checked" : "");
      lbl.innerHTML =
        '<input type="checkbox" class="profCheck" value="' + esc(r.dir_name) + '"' + (initChecked ? " checked" : "") + '>' +
        '<span class="prof-name">' + esc(r.display_name) + '</span>' +
        '<span class="prof-container mono">' + esc(cidLabel) + '</span>' +
        '<span class="prof-metrics mono">' + r.total_rows + ' C / ' + lsCnt + ' LS</span>';
      const cb = lbl.querySelector("input");
      cb.addEventListener("change", function() {
        lbl.classList.toggle("is-checked", cb.checked);
        if (!loadedBundleData && isPersistableBrowserId(currentSourceId)) {
          saveUncheckedSourceProfilesFromDom(currentSourceId);
        }
        reloadProfileCatalogs();
      });
      strip.appendChild(lbl);

      const tr = document.createElement("tr");
      tr.innerHTML =
        '<td class="mono">' + esc(r.display_name) + " (" + esc(r.dir_name) + ")</td>" +
        "<td>" + esc((r.spaces || []).join(", ") || "—") + "</td>" +
        '<td class="mono">' + (Number(r.total_rows) || 0) + " (加密 " + (Number(r.encrypted_rows) || 0) + ")</td>" +
        '<td class="mono">' + (Number(r.ls_origins_count) || 0) + " 源 / " + (Number(lsCnt) || 0) + " 键</td>" +
        '<td class="mono">' + esc(cidLabel) + (r.needs_creation ? " (新建)" : "") + "</td>" +
        "<td>" + esc(r.match_reason) + "</td>";
      mbody.appendChild(tr);
    });

    catalogLoadingLocksProfiles = false;
    const srcLabelForLoad = loadedBundleData ? ("会话包「" + loadedBundleName + "」") : currentSourceName;
    catalogLoadingTextVal = "正在读取 " + srcLabelForLoad + " → " + currentTargetName + " 的站点会话与拓展状态…";
    catalogLoadingBadgeText = "正在读取列表…";
    syncControlsState();

    const catRes = await Promise.all([
      loadSitesCatalog(opSeq, options.clearOnFailure !== false),
      loadExtensionsCatalog(opSeq, options.clearOnFailure !== false)
    ]);
    if (opSeq !== catalogOpSeq) return false;
    return Boolean(catRes[0] !== false && catRes[1] !== false);
  } catch (err) {
    if (opSeq !== catalogOpSeq) return false;
    targetStatusState = "error";
    targetStatusMessage = "检测失败";
    targetStatusTitle = (err && err.message) || "检测失败";
    ["sourceBrowser", "targetBrowser", "zenProfile"].forEach(function(id) {
      const el = document.getElementById(id);
      if (el && el.options.length === 1 && !el.options[0].value) {
        el.options[0].textContent = "加载失败";
      }
    });
    const strip = document.getElementById("profilesStrip");
    if (options.clearOnFailure || (strip && !strip.querySelector(".profCheck"))) {
      if (strip) strip.innerHTML = '<span class="field-label">未能读取来源配置</span>';
      const mbody = document.getElementById("mappingTableBody");
      if (mbody) mbody.innerHTML = "";
    }
    if (options.clearOnFailure || !allSites.length) {
      resetSitesCatalogToError("加载失败：请查看上方提示或点击右上角「刷新」重试");
    }
    if (options.clearOnFailure || !allExtensions.length) {
      resetExtensionsCatalogToError("加载失败：请查看上方提示或点击右上角「刷新」重试");
    }
    showNotice("error", err.message);
    return false;
  } finally {
    endCatalogLoading(opSeq);
  }
}

async function loadSitesCatalog(expectedOpSeq, clearOnError) {
  const mySitesSeq = (expectedOpSeq !== undefined) ? expectedOpSeq : (++sitesReqSeq);
  sitesReqSeq = mySitesSeq;
  const profs = getCheckedProfiles();
  if (!profs.length) {
    allSites = [];
    lastClickedIdx = -1;
    document.getElementById("trackerCountLabel").textContent = "0";
    renderSitesTable();
    return true;
  }
  try {
    const res = await api("/api/sites", {
      source_browser: loadedBundleData ? null : (currentSourceId || null),
      target_browser: currentTargetId || null,
      zen_profile: document.getElementById("zenProfile").value,
      arc_profiles: profs,
      bundle_data: loadedBundleData
    });
    if (mySitesSeq !== sitesReqSeq || (expectedOpSeq !== undefined && expectedOpSeq !== catalogOpSeq)) return false;
    allSites = res.sites || [];
    lastClickedIdx = -1;
    const trackerCnt = allSites.filter(function(s) { return s.is_tracker_domain; }).length;
    document.getElementById("trackerCountLabel").textContent = String(trackerCnt);

    if (!initializedSelection) {
      selectedDomains = new Set(allSites.filter(function(s) { return !s.is_tracker_domain && usableCountsForSite(s).total > 0; }).map(function(s) { return s.base_domain; }));
      initializedSelection = true;
    } else {
      const valid = new Set(allSites.filter(function(s) { return usableCountsForSite(s).total > 0; }).map(function(s) { return s.base_domain; }));
      selectedDomains = new Set(Array.from(selectedDomains).filter(function(d) { return valid.has(d); }));
    }
    renderSitesTable();
    return true;
  } catch (err) {
    if (mySitesSeq === sitesReqSeq && (expectedOpSeq === undefined || expectedOpSeq === catalogOpSeq)) {
      if (clearOnError !== false || !allSites.length) {
        resetSitesCatalogToError("加载站点列表失败：请查看上方提示或点击右上角「刷新」重试");
      }
      showNotice("error", err.message);
    }
    return false;
  }
}

function renderSitesTable() {
  const hideTrackers = document.getElementById("hideTrackers").checked;
  const q = document.getElementById("siteSearch").value.trim().toLowerCase();
  document.getElementById("searchClearBtn").hidden = !q;
  const sortMode = document.getElementById("siteSort").value;

  const basePool = allSites.filter(function(s) {
    if (hideTrackers && s.is_tracker_domain) return false;
    return usableCountsForSite(s).total > 0;
  });

  document.getElementById("viewSiteCount").textContent = String(basePool.length);
  document.getElementById("cnt-all").textContent = String(basePool.length);
  document.getElementById("cnt-auth").textContent = String(basePool.filter(function(s) { return s.has_auth_signal; }).length);
  document.getElementById("cnt-ls").textContent = String(basePool.filter(function(s) { return usableCountsForSite(s).ls > 0; }).length);
  document.getElementById("cnt-missing").textContent = String(basePool.filter(function(s) { return isSiteMissingOnTarget(s); }).length);
  document.getElementById("cnt-selected").textContent = String(basePool.filter(function(s) { return selectedDomains.has(s.base_domain); }).length);

  const filtered = basePool.filter(function(s) {
    if (activeTab === "auth" && !s.has_auth_signal) return false;
    if (activeTab === "ls" && !(usableCountsForSite(s).ls > 0)) return false;
    if (activeTab === "missing" && !isSiteMissingOnTarget(s)) return false;
    if (activeTab === "selected" && !selectedDomains.has(s.base_domain)) return false;
    if (q) {
      const hitDom = s.base_domain.toLowerCase().includes(q);
      const hitHost = (s.hosts || []).some(function(h) { return h.toLowerCase().includes(q); });
      const hitCk = (s.cookie_names || []).some(function(n) { return n.toLowerCase().includes(q); });
      const hitLs = (s.ls_auth_keys || []).some(function(k) { return k.toLowerCase().includes(q); }) ||
                    (s.ls_origins || []).some(function(o) { return o.toLowerCase().includes(q); });
      if (!hitDom && !hitHost && !hitCk && !hitLs) return false;
    }
    return true;
  });

  filtered.sort(function(a, b) {
    const ua = usableCountsForSite(a), ub = usableCountsForSite(b);
    if (sortMode === "recent") return ((b.last_active_ms || 0) - (a.last_active_ms || 0)) || a.base_domain.localeCompare(b.base_domain);
    if (sortMode === "count") return (ub.cookies - ua.cookies) || (ub.ls - ua.ls) || a.base_domain.localeCompare(b.base_domain);
    if (sortMode === "ls") return (ub.ls - ua.ls) || (ub.cookies - ua.cookies) || a.base_domain.localeCompare(b.base_domain);
    if (sortMode === "alpha") return a.base_domain.localeCompare(b.base_domain);
    if (a.has_auth_signal !== b.has_auth_signal) return a.has_auth_signal ? -1 : 1;
    if (a.is_tracker_domain !== b.is_tracker_domain) return a.is_tracker_domain ? 1 : -1;
    return (ub.total - ua.total) || a.base_domain.localeCompare(b.base_domain);
  });

  visibleList = filtered;
  if (lastClickedIdx >= filtered.length) lastClickedIdx = -1;

  const tbody = document.getElementById("sitesBody");
  const master = document.getElementById("masterCheck");
  if (!filtered.length) {
    let emptyMsg = "当前筛选条件下无匹配站点";
    const totalProfChips = document.querySelectorAll(".profCheck").length;
    const checkedProfChips = getCheckedProfiles().length;
    if (totalProfChips > 0 && checkedProfChips === 0) {
      emptyMsg = "请至少勾选上方一个「来源配置」以加载对应的站点会话";
    } else if (!allSites.length && !loadedBundleData) {
      emptyMsg = (currentSourceId && currentSourceId === currentTargetId)
        ? "本地仅检测到一款浏览器，可点击上方「加载会话文件...」导入会话包"
        : "当前来源浏览器暂无可迁移的站点会话，可在左上角切换其他来源浏览器或加载会话文件";
    }
    tbody.innerHTML = '<tr><td colspan="6" class="empty-state">' + esc(emptyMsg) + '</td></tr>';
    master.checked = false;
    master.indeterminate = false;
    updateSummaryBar();
    return;
  }

  const selVisCnt = filtered.filter(function(s) { return selectedDomains.has(s.base_domain); }).length;
  master.checked = selVisCnt === filtered.length;
  master.indeterminate = selVisCnt > 0 && selVisCnt < filtered.length;
  const incSess = document.getElementById("includeSession").checked;
  const incLS = document.getElementById("includeLocalStorage").checked;

  const htmlParts = [];
  filtered.forEach(function(s, idx) {
    const isSel = selectedDomains.has(s.base_domain);
    const isExp = expandedDomains.has(s.base_domain);
    const hasCkAuth = (s.auth_cookie_names || []).length > 0;
    const hasLsAuth = (s.ls_auth_keys || []).length > 0;
    const hasIdbAuth = (s.idb_auth_keys || []).length > 0;

    let sigHtml = "";
    if (s.has_auth_signal) {
      let modeLabel = "Cookie 凭证";
      if (hasIdbAuth && (hasCkAuth || hasLsAuth)) modeLabel = "复合 + Firebase IDB";
      else if (hasIdbAuth) modeLabel = "Firebase IDB 凭证";
      else if (hasCkAuth && hasLsAuth) modeLabel = "Cookie + LS 凭证";
      else if (hasLsAuth) modeLabel = "LS 令牌";
      const sampleKeys = [].concat(s.idb_auth_keys || [], s.ls_auth_keys || [], s.auth_cookie_names || []).slice(0, 2).join(", ");
      sigHtml = '<div class="signal-cell"><span class="micro-tag is-auth"><span class="status-dot is-ok"></span>' + modeLabel + '</span>' +
                (sampleKeys ? '<span class="signal-keys mono" title="' + esc(sampleKeys) + '">' + esc(sampleKeys) + '</span>' : '') + '</div>';
    } else if (s.is_tracker_domain) {
      sigHtml = '<div class="signal-cell"><span class="micro-tag is-muted">追踪域</span></div>';
    } else {
      sigHtml = '<div class="signal-cell"><span class="micro-tag is-muted">常规站点</span></div>';
    }

    const uRow = usableCountsForSite(s);
    let ckCell = '<span class="mono cell-primary">' + uRow.persistent + '</span>';
    if (uRow.session > 0) {
      ckCell += '<span class="mono cell-sub">+' + uRow.session + ' 会话</span>';
    } else if (!incSess && (s.session_count || 0) > 0) {
      ckCell += '<span class="mono cell-sub">(' + s.session_count + ' 略)</span>';
    }
    const strippedWafRow = uRow.strippedWaf || 0;
    if (strippedWafRow > 0) {
      ckCell += '<span class="mono cell-sub">(已剥离 ' + strippedWafRow + ' WAF)</span>';
    }

    let lsCell = '<span class="mono cell-sub">—</span>';
    if ((s.ls_key_count || 0) > 0 || hasIdbAuth) {
      const parts = [];
      if ((s.ls_key_count || 0) > 0) {
        parts.push(incLS ? ('<span class="mono cell-primary">' + s.ls_key_count + '</span><span class="cell-sub">键</span>') : ('<span class="mono cell-sub">' + s.ls_key_count + ' 略</span>'));
      }
      if (hasIdbAuth) {
        parts.push(incLS ? '<span class="micro-tag">IDB</span>' : '<span class="cell-sub">IDB 略</span>');
      }
      lsCell = parts.join(" ");
    }

    let zenBadge = "";
    const zCk = s.zen_existing_count || 0;
    const zLs = incLS ? (s.zen_ls_key_count || 0) : 0;
    if (isSiteMissingOnTarget(s)) {
      zenBadge = '<span class="micro-tag"><span class="zen-badge-txt">未收录</span></span>';
    } else if (s.arc_has_newer) {
      zenBadge = '<span class="micro-tag" title="' + esc(currentSourceName) + ' 较新"><span class="status-dot is-warn"></span><span class="zen-badge-txt">' + esc(currentSourceName) + ' 较新</span></span>';
    } else {
      zenBadge = '<span class="micro-tag is-muted" title="' + esc(currentTargetName) + ' 已有 (' + (zCk + zLs) + ')"><span class="zen-badge-txt">' + esc(currentTargetName) + ' 已有 (' + (zCk + zLs) + ')</span></span>';
    }

    const hasSso = (s.sso_linked_domains || []).length > 0;
    htmlParts.push(
      '<tr class="site-row' + (isSel ? ' is-selected' : '') + '" data-idx="' + idx + '">' +
        '<td class="col-check"><input type="checkbox" class="row-cb" data-idx="' + idx + '"' + (isSel ? ' checked' : '') + '></td>' +
        '<td class="col-domain"><div class="domain-cell' + (hasSso ? ' has-sso' : '') + '">' +
          '<button type="button" class="disclose-btn' + (isExp ? ' is-open' : '') + '" data-disclose="' + esc(s.base_domain) + '" title="展开存储明细">' +
            '<svg class="svg-icon svg-xs" viewBox="0 0 16 16"><path d="M6 4l4 4-4 4"/></svg>' +
          '</button>' +
          '<span class="domain-name mono" title="' + esc(s.base_domain) + '">' + esc(s.base_domain) + '</span>' +
          (hasSso ? ('<span class="micro-tag is-muted mono sso-tag" title="SSO 关联主域: ' + esc(s.sso_linked_domains.join(", ")) + '"><span class="sso-tag-txt">SSO: ' + esc(s.sso_linked_domains.join(", ")) + '</span></span>') : '') +
        '</div></td>' +
        '<td class="col-signal">' + sigHtml + '</td>' +
        '<td class="col-cookies"><div class="num-cell">' + ckCell + '</div></td>' +
        '<td class="col-ls"><div class="num-cell">' + lsCell + '</div></td>' +
        '<td class="col-zen"><div class="zen-meta">' + zenBadge + '<span class="time-text mono">' + esc(formatRelTime(s.last_active_ms)) + '</span></div></td>' +
      '</tr>'
    );

    if (isExp) {
      const authCkSet = new Set(s.auth_cookie_names || []);
      const hostsHtml = (s.hosts || []).map(function(h) { return '<span class="key-chip mono">' + esc(h) + '</span>'; }).join("") || '<span class="cell-sub">—</span>';
      const ckNamesHtml = (s.cookie_names || []).map(function(n) {
        return '<span class="key-chip mono' + (authCkSet.has(n) ? ' is-auth' : '') + '">' + esc(n) + '</span>';
      }).join("") || '<span class="cell-sub">无 HTTP Cookie</span>';
      const lsItemsHtml = [].concat(
        (s.ls_origins || []).map(function(o) { return '<span class="key-chip mono">' + esc(o) + '</span>'; }),
        (s.ls_auth_keys || []).map(function(k) { return '<span class="key-chip mono is-auth">' + esc(k) + '</span>'; })
      ).join("") || '<span class="cell-sub">无 Local Storage 数据</span>';
      const dbscNote = s.is_dbsc_risk
        ? '<div class="detail-note">提示: Google 账号在 Chromium 147+ 可能启用硬件绑定会话 (DBSC)；整站覆盖可修复凭证撕裂，若 15-30 分钟后仍被要求验证，在目标浏览器内登录一次即可生成持久非硬件绑定会话。</div>'
        : '';

      htmlParts.push(
        '<tr class="detail-row"><td colspan="6">' +
          '<div class="detail-grid">' +
            '<div class="detail-block"><div class="detail-head"><span>关联子域与主机</span><span class="mono">' + (s.hosts || []).length + '</span></div><div class="chip-list">' + hostsHtml + '</div></div>' +
            '<div class="detail-block"><div class="detail-head"><span>Cookie 键名</span><span class="mono">' + (s.cookie_names || []).length + '</span></div><div class="chip-list">' + ckNamesHtml + '</div></div>' +
            '<div class="detail-block"><div class="detail-head"><span>Local Storage 源与凭证键</span><span class="mono">' + (s.ls_key_count || 0) + ' 键</span></div><div class="chip-list">' + lsItemsHtml + '</div>' + dbscNote + '</div>' +
          '</div>' +
        '</td></tr>'
      );
    }
  });

  tbody.innerHTML = htmlParts.join("");
  updateSummaryBar();
}

function toggleDomainWithSso(bd, nextChecked) {
  if (nextChecked) selectedDomains.add(bd); else selectedDomains.delete(bd);
  if (document.getElementById("autoLinkSso").checked) {
    const hideTrk = document.getElementById("hideTrackers").checked;
    const entry = allSites.find(function(x) { return x.base_domain === bd; });
    if (entry && (entry.sso_linked_domains || []).length) {
      entry.sso_linked_domains.forEach(function(peer) {
        if (nextChecked) {
          const pe = allSites.find(function(x) { return x.base_domain === peer; });
          if (pe && !(hideTrk && pe.is_tracker_domain) && usableCountsForSite(pe).total > 0) selectedDomains.add(peer);
        } else {
          selectedDomains.delete(peer);
        }
      });
    }
  }
}

function applyRangeSelection(idx, nextChecked, shiftKey) {
  if (shiftKey && lastClickedIdx >= 0 && lastClickedIdx < visibleList.length) {
    const lo = Math.min(lastClickedIdx, idx);
    const hi = Math.max(lastClickedIdx, idx);
    for (let i = lo; i <= hi; i++) {
      toggleDomainWithSso(visibleList[i].base_domain, nextChecked);
    }
  } else if (idx >= 0 && idx < visibleList.length) {
    toggleDomainWithSso(visibleList[idx].base_domain, nextChecked);
  }
  lastClickedIdx = idx;
  renderSitesTable();
}

function setViewMode(nextView, skipSave) {
  activeView = (nextView === "extensions") ? "extensions" : "sites";
  if (!skipSave) saveWorkbenchViewToPrefs(activeView);
  const isExt = (activeView === "extensions");
  document.querySelectorAll("#viewModeTabs .seg-btn").forEach(function(b) {
    b.classList.toggle("is-active", b.dataset.view === activeView);
  });
  document.getElementById("filterTabs").hidden = isExt;
  document.getElementById("hideTrackersWrap").hidden = isExt;
  document.getElementById("sitesInspectorWrap").hidden = isExt;
  document.getElementById("extFilterTabs").hidden = !isExt;
  document.getElementById("installMissingExtWrap").hidden = !isExt;
  document.getElementById("extsInspectorWrap").hidden = !isExt;
}

function extConfigTotal(e) {
  return (e.storage_local_count || 0) + (e.storage_sync_count || 0) + (e.ext_ls_count || 0) + (e.idb_item_count || 0);
}

async function loadExtensionsCatalog(expectedOpSeq, clearOnError) {
  const myExtsSeq = (expectedOpSeq !== undefined) ? expectedOpSeq : (++extsReqSeq);
  extsReqSeq = myExtsSeq;
  const profs = getCheckedProfiles();
  if (!profs.length) {
    allExtensions = [];
    lastClickedExtIdx = -1;
    renderExtensionsTable();
    return true;
  }
  try {
    const res = await api("/api/extensions", {
      source_browser: loadedBundleData ? null : (currentSourceId || null),
      target_browser: currentTargetId || null,
      zen_profile: document.getElementById("zenProfile").value,
      arc_profiles: profs,
      bundle_data: loadedBundleData
    });
    if (myExtsSeq !== extsReqSeq || (expectedOpSeq !== undefined && expectedOpSeq !== catalogOpSeq)) return false;
    allExtensions = res.extensions || [];
    lastClickedExtIdx = -1;
    if (!initializedExtSelection) {
      selectedExtIds = new Set(
        allExtensions.filter(function(e) { return e.can_migrate && e.enabled; }).map(function(e) { return e.ext_key; })
      );
      initializedExtSelection = true;
    } else {
      const valid = new Set(allExtensions.filter(function(e) { return e.can_migrate; }).map(function(e) { return e.ext_key; }));
      selectedExtIds = new Set(Array.from(selectedExtIds).filter(function(k) { return valid.has(k); }));
    }
    renderExtensionsTable();
    return true;
  } catch (err) {
    if (myExtsSeq === extsReqSeq && (expectedOpSeq === undefined || expectedOpSeq === catalogOpSeq)) {
      if (clearOnError !== false || !allExtensions.length) {
        resetExtensionsCatalogToError("加载拓展列表失败：请查看上方提示或点击右上角「刷新」重试");
      }
      showNotice("error", err.message);
    }
    return false;
  }
}

function renderExtensionsTable() {
  const q = document.getElementById("extSearch").value.trim().toLowerCase();
  document.getElementById("extSearchClearBtn").hidden = !q;
  const sortMode = document.getElementById("extSort").value;
  const incExtGlobal = document.getElementById("includeExtensions").checked;

  document.getElementById("viewExtCount").textContent = String(allExtensions.length);
  document.getElementById("ecnt-all").textContent = String(allExtensions.length);
  document.getElementById("ecnt-cfg").textContent = String(allExtensions.filter(function(e) { return e.has_config; }).length);
  document.getElementById("ecnt-missing").textContent = String(allExtensions.filter(function(e) { return !e.target_installed; }).length);
  document.getElementById("ecnt-enabled").textContent = String(allExtensions.filter(function(e) { return e.enabled; }).length);
  document.getElementById("ecnt-disabled").textContent = String(allExtensions.filter(function(e) { return !e.enabled; }).length);
  document.getElementById("ecnt-selected").textContent = String(allExtensions.filter(function(e) { return selectedExtIds.has(e.ext_key); }).length);

  const filtered = allExtensions.filter(function(e) {
    if (activeExtTab === "cfg" && !e.has_config) return false;
    if (activeExtTab === "missing" && e.target_installed) return false;
    if (activeExtTab === "enabled" && !e.enabled) return false;
    if (activeExtTab === "disabled" && e.enabled) return false;
    if (activeExtTab === "selected" && !selectedExtIds.has(e.ext_key)) return false;
    if (q) {
      const hitName = (e.name || "").toLowerCase().includes(q);
      const hitSid = (e.source_id || "").toLowerCase().includes(q);
      const hitTid = (e.target_id || "").toLowerCase().includes(q);
      const hitSlug = (e.amo_slug || "").toLowerCase().includes(q);
      const hitDesc = (e.description || "").toLowerCase().includes(q);
      const hitKeys = (e.sample_keys || []).some(function(k) { return String(k).toLowerCase().includes(q); });
      if (!hitName && !hitSid && !hitTid && !hitSlug && !hitDesc && !hitKeys) return false;
    }
    return true;
  });

  filtered.sort(function(a, b) {
    const ca = extConfigTotal(a), cb = extConfigTotal(b);
    if (sortMode === "config") return (cb - ca) || a.name.localeCompare(b.name);
    if (sortMode === "idb") return ((b.idb_item_count || 0) - (a.idb_item_count || 0)) || (cb - ca) || a.name.localeCompare(b.name);
    if (sortMode === "alpha") return a.name.localeCompare(b.name);
    if (a.can_migrate !== b.can_migrate) return a.can_migrate ? -1 : 1;
    if (a.enabled !== b.enabled) return a.enabled ? -1 : 1;
    if (a.has_config !== b.has_config) return a.has_config ? -1 : 1;
    return (cb - ca) || a.name.localeCompare(b.name);
  });

  visibleExtList = filtered;
  if (lastClickedExtIdx >= filtered.length) lastClickedExtIdx = -1;

  const tbody = document.getElementById("extsBody");
  const master = document.getElementById("extMasterCheck");
  if (!filtered.length) {
    const totalProfChips = document.querySelectorAll(".profCheck").length;
    const checkedProfChips = getCheckedProfiles().length;
    let emptyMsg = "当前筛选条件下无匹配拓展";
    if (totalProfChips > 0 && checkedProfChips === 0) {
      emptyMsg = "请至少勾选上方一个「来源配置」以加载对应的拓展与配置";
    } else if (!allExtensions.length) {
      emptyMsg = loadedBundleData
        ? "当前会话包中未包含拓展与配置数据（导出时勾选「同步拓展与配置」即可打包）"
        : "当前来源浏览器未检测到已安装的 WebExtension 拓展";
    }
    tbody.innerHTML = '<tr><td colspan="6" class="empty-state">' + esc(emptyMsg) + '</td></tr>';
    master.checked = false;
    master.indeterminate = false;
    updateSummaryBar();
    return;
  }

  const migratableVis = filtered.filter(function(e) { return e.can_migrate; });
  const selExtVisCnt = migratableVis.filter(function(e) { return selectedExtIds.has(e.ext_key); }).length;
  master.checked = migratableVis.length > 0 && selExtVisCnt === migratableVis.length;
  master.indeterminate = selExtVisCnt > 0 && selExtVisCnt < migratableVis.length;

  const htmlParts = [];
  filtered.forEach(function(e, idx) {
    const isSel = e.can_migrate && selectedExtIds.has(e.ext_key);
    const isExp = expandedExtIds.has(e.ext_key);
    const locCnt = e.storage_local_count || 0;
    const synCnt = e.storage_sync_count || 0;
    const elsCnt = e.ext_ls_count || 0;
    const idbCnt = e.idb_item_count || 0;

    let planTag = "";
    if (!e.can_migrate) {
      planTag = '<span class="micro-tag is-muted">' + esc(e.install_label || "暂不支持自动映射") + '</span>';
    } else if (e.install_mode === "already_installed") {
      const dotCls = (e.enabled && e.target_enabled) ? "is-ok" : "is-warn";
      planTag = '<span class="micro-tag is-auth"><span class="status-dot ' + dotCls + '"></span>' + esc(e.install_label) + '</span>';
    } else {
      const dotCls = e.enabled ? "is-ok" : "is-warn";
      planTag = '<span class="micro-tag is-auth"><span class="status-dot ' + dotCls + '"></span>' + esc(e.install_label) + '</span>';
    }
    const samplePreview = (e.sample_keys || []).slice(0, 3).join(", ");
    const subHint = samplePreview || (e.target_id ? ("目标 ID: " + e.target_id) : (e.amo_slug ? ("AMO: " + e.amo_slug) : ""));
    const planHtml = '<div class="signal-cell">' + planTag +
      (subHint ? '<span class="signal-keys mono" title="' + esc(subHint) + '">' + esc(subHint) + '</span>' : '') + '</div>';

    let stCell = '<span class="mono cell-sub">—</span>';
    if (locCnt + synCnt + elsCnt > 0) {
      const stParts = [];
      if (locCnt > 0) stParts.push('<span class="mono cell-primary">' + locCnt + '</span><span class="cell-sub">本地</span>');
      if (synCnt > 0) stParts.push('<span class="mono cell-sub">+' + synCnt + ' 同步</span>');
      if (elsCnt > 0) stParts.push('<span class="mono cell-sub">+' + elsCnt + ' LS</span>');
      stCell = stParts.join(" ");
    }

    let idbCell = '<span class="mono cell-sub">—</span>';
    if (idbCnt > 0 || (e.idb_databases || []).length > 0) {
      idbCell = (idbCnt > 0 ? ('<span class="mono cell-primary">' + idbCnt + '</span><span class="cell-sub">项</span> ') : '') +
        '<span class="micro-tag">IDB</span>';
    }

    let tgtBadge = "";
    if (e.target_installed && e.target_enabled) {
      tgtBadge = '<span class="micro-tag is-muted"><span class="status-dot is-ok"></span><span class="zen-badge-txt">目标已启用</span></span>';
    } else if (e.target_installed) {
      tgtBadge = '<span class="micro-tag"><span class="status-dot is-warn"></span><span class="zen-badge-txt">目标已装(禁用)</span></span>';
    } else {
      tgtBadge = '<span class="micro-tag"><span class="zen-badge-txt">未安装</span></span>';
    }
    const srcProfLabel = (e.source_profiles || [])[0] || "";

    const extraBadges = [];
    extraBadges.push('<span class="micro-tag is-muted mono sso-tag"><span class="sso-tag-txt">v' + esc(e.version || "1.0") + '</span></span>');
    if (!e.enabled) extraBadges.push('<span class="micro-tag sso-tag" title="来源未开启：迁移后自动保留禁用状态"><span class="status-dot is-warn"></span><span class="sso-tag-txt">未开启</span></span>');
    else if (e.is_unpacked) extraBadges.push('<span class="micro-tag sso-tag"><span class="sso-tag-txt">开发版</span></span>');
    if (e.pinned) extraBadges.push('<span class="micro-tag is-muted sso-tag" title="已固定到工具栏"><span class="sso-tag-txt">已固定</span></span>');
    if (e.allow_incognito) extraBadges.push('<span class="micro-tag is-muted sso-tag" title="允许在隐私/无痕窗口中运行"><span class="sso-tag-txt">隐私窗口</span></span>');

    const rowCls = "site-row" + (isSel && incExtGlobal ? " is-selected" : "") + (!e.can_migrate ? " is-disabled-row" : "");
    htmlParts.push(
      '<tr class="' + rowCls + '" data-ext-idx="' + idx + '">' +
        '<td class="col-check"><input type="checkbox" class="ext-row-cb" data-ext-idx="' + idx + '"' + (isSel ? ' checked' : '') + (!e.can_migrate ? ' disabled' : '') + '></td>' +
        '<td class="col-domain"><div class="domain-cell has-sso">' +
          '<button type="button" class="disclose-btn' + (isExp ? ' is-open' : '') + '" data-ext-disclose="' + esc(e.ext_key) + '" title="展开拓展与配置详情">' +
            '<svg class="svg-icon svg-xs" viewBox="0 0 16 16"><path d="M6 4l4 4-4 4"/></svg>' +
          '</button>' +
          '<span class="domain-name" title="' + esc(e.name + (e.description ? (" — " + e.description) : "")) + '">' + esc(e.name) + '</span>' +
          extraBadges.join("") +
        '</div></td>' +
        '<td class="col-signal">' + planHtml + '</td>' +
        '<td class="col-ext-storage"><div class="num-cell">' + stCell + '</div></td>' +
        '<td class="col-ext-idb"><div class="num-cell">' + idbCell + '</div></td>' +
        '<td class="col-zen"><div class="zen-meta">' + tgtBadge + '<span class="time-text mono" title="' + esc((e.source_profiles || []).join(", ")) + '">' + esc(srcProfLabel) + '</span></div></td>' +
      '</tr>'
    );

    if (isExp) {
      const idChips = [
        '<span class="key-chip mono">来源 (' + esc(e.source_engine) + '): ' + esc(e.source_id) + '</span>',
        '<span class="key-chip mono is-auth">目标 (' + esc(e.target_engine) + '): ' + esc(e.target_id || (e.amo_slug ? ("AMO/" + e.amo_slug) : "自动匹配")) + '</span>',
        '<span class="key-chip mono">匹配依据: ' + esc(e.match_source || "name") + '</span>'
      ].join("");

      const layerChips = [];
      layerChips.push('<span class="key-chip mono' + (e.enabled ? ' is-auth' : '') + '">状态: ' + (e.enabled ? '已启用' : '未开启(保留禁用)') + '</span>');
      if (e.allow_incognito) layerChips.push('<span class="key-chip mono is-auth">隐私窗口: 允许</span>');
      if (e.pinned) layerChips.push('<span class="key-chip mono is-auth">工具栏: 已固定</span>');
      layerChips.push('<span class="key-chip mono' + (locCnt > 0 ? ' is-auth' : '') + '">storage.local: ' + locCnt + ' 键</span>');
      layerChips.push('<span class="key-chip mono' + (synCnt > 0 ? ' is-auth' : '') + '">storage.sync: ' + synCnt + ' 键</span>');
      if (elsCnt > 0) layerChips.push('<span class="key-chip mono is-auth">extension LS: ' + elsCnt + ' 键</span>');
      (e.idb_databases || []).forEach(function(dbn) {
        layerChips.push('<span class="key-chip mono is-auth">IDB: ' + esc(dbn) + '</span>');
      });

      const sampleHtml = (e.sample_keys || []).map(function(k) {
        return '<span class="key-chip mono is-auth">' + esc(k) + '</span>';
      }).join("") || '<span class="cell-sub">无自定义配置键（仅安装/对齐拓展本体）</span>';

      htmlParts.push(
        '<tr class="detail-row"><td colspan="6">' +
          '<div class="detail-grid">' +
            '<div class="detail-block"><div class="detail-head"><span>跨内核标识映射</span><span class="mono">' + esc(e.install_mode) + '</span></div><div class="chip-list">' + idChips + '</div></div>' +
            '<div class="detail-block"><div class="detail-head"><span>配置存储分层</span><span class="mono">' + extConfigTotal(e) + ' 项</span></div><div class="chip-list">' + layerChips.join("") + '</div></div>' +
            '<div class="detail-block"><div class="detail-head"><span>配置键名采样</span><span class="mono">' + (e.sample_keys || []).length + '</span></div><div class="chip-list">' + sampleHtml + '</div></div>' +
          '</div>' +
        '</td></tr>'
      );
    }
  });

  tbody.innerHTML = htmlParts.join("");
  updateSummaryBar();
}

function applyExtRangeSelection(idx, nextChecked, shiftKey) {
  if (idx < 0 || idx >= visibleExtList.length) return;
  if (!document.getElementById("includeExtensions").checked && nextChecked) {
    document.getElementById("includeExtensions").checked = true;
    saveWorkbenchControlsToPrefs();
  }
  if (shiftKey && lastClickedExtIdx >= 0 && lastClickedExtIdx < visibleExtList.length) {
    const lo = Math.min(lastClickedExtIdx, idx);
    const hi = Math.max(lastClickedExtIdx, idx);
    for (let i = lo; i <= hi; i++) {
      if (!visibleExtList[i].can_migrate) continue;
      if (nextChecked) selectedExtIds.add(visibleExtList[i].ext_key);
      else selectedExtIds.delete(visibleExtList[i].ext_key);
    }
  } else if (visibleExtList[idx].can_migrate) {
    if (nextChecked) selectedExtIds.add(visibleExtList[idx].ext_key);
    else selectedExtIds.delete(visibleExtList[idx].ext_key);
  }
  lastClickedExtIdx = idx;
  renderExtensionsTable();
}

function updateSummaryBar() {
  let siteCnt = 0, ckTotal = 0, lsTotal = 0;
  const usableByDomain = Object.create(null);
  let usablePoolCount = 0;
  const hideTrk = document.getElementById("hideTrackers").checked;
  allSites.forEach(function(s) {
    if (hideTrk && s.is_tracker_domain) return;
    const u = usableCountsForSite(s);
    if (u.total <= 0) return;
    usablePoolCount++;
    usableByDomain[s.base_domain] = s;
    if (!selectedDomains.has(s.base_domain)) return;
    siteCnt++;
    ckTotal += u.cookies;
    lsTotal += u.ls;
  });
  let implicitSsoCnt = 0;
  if (siteCnt > 0 && document.getElementById("autoLinkSso").checked) {
    const extraSso = new Set();
    allSites.forEach(function(s) {
      if (!selectedDomains.has(s.base_domain) || !usableByDomain[s.base_domain]) return;
      (s.sso_linked_domains || []).forEach(function(peer) {
        if (usableByDomain[peer] && !selectedDomains.has(peer)) extraSso.add(peer);
      });
    });
    implicitSsoCnt = extraSso.size;
  }

  const incExt = document.getElementById("includeExtensions").checked;
  const migratableExts = allExtensions.filter(function(e) { return e.can_migrate; });
  let extCnt = 0, extCfgItems = 0;
  if (incExt) {
    migratableExts.forEach(function(e) {
      if (!selectedExtIds.has(e.ext_key)) return;
      extCnt++;
      extCfgItems += extConfigTotal(e);
    });
  }

  const ssoNote = implicitSsoCnt > 0 ? (" +" + implicitSsoCnt + " SSO关联") : "";
  let summaryStr = "已选 " + siteCnt + ssoNote + " / " + usablePoolCount + " 站点 (" + ckTotal + " Cookie · " + lsTotal + " LS)";
  if (incExt) {
    summaryStr += " · " + extCnt + " / " + migratableExts.length + " 拓展 (" + extCfgItems + " 项配置)";
  } else if (allExtensions.length > 0) {
    summaryStr += " · 拓展同步已关";
  }
  document.getElementById("selectionSummary").textContent = catalogLoading
    ? (catalogLoadingTextVal || "正在同步站点与拓展目录…")
    : summaryStr;

  const impLbl = document.getElementById("btnImportLabel");
  if (busy && activeBusyMode === "import") {
    impLbl.textContent = "正在导入…";
  } else if (siteCnt > 0 && incExt && extCnt > 0) {
    impLbl.textContent = "备份并一键导入 (站点 + 拓展)";
  } else if (siteCnt === 0 && incExt && extCnt > 0) {
    impLbl.textContent = "备份并一键导入所选拓展";
  } else {
    impLbl.textContent = "备份并导入所选站点";
  }

  const hasWork = (siteCnt > 0) || (incExt && extCnt > 0);
  const lockActions = Boolean(busy || catalogLoading);
  document.getElementById("btnDryRun").disabled = lockActions || !hasWork;
  document.getElementById("btnImport").disabled = lockActions || !hasWork;
  document.getElementById("btnExport").disabled = lockActions || !hasWork;
  document.getElementById("btnRollback").disabled = lockActions;
}

function syncControlsState() {
  const spinMode = busy ? activeBusyMode : "none";
  document.getElementById("spinDry").hidden = (spinMode !== "dry");
  document.getElementById("spinImp").hidden = (spinMode !== "import");
  document.getElementById("spinExp").hidden = (spinMode !== "export");
  document.getElementById("spinRb").hidden = (spinMode !== "rollback");
  document.getElementById("spinOpenTgt").hidden = (spinMode !== "open_target");
  document.getElementById("spinBundle").hidden = (spinMode !== "bundle");

  document.getElementById("btnDryRunLabel").textContent = (spinMode === "dry") ? "正在预演…" : "模拟预演";
  document.getElementById("btnExportLabel").textContent = (spinMode === "export") ? "正在导出…" : "导出所选 (.json)";
  if (spinMode === "rollback") {
    document.getElementById("btnRollbackLabel").textContent = "正在回滚…";
  } else if (!rollbackArmed) {
    document.getElementById("btnRollbackLabel").textContent = "回滚上次备份";
  }
  const openLbl = document.getElementById("openTargetBtnLabel");
  if (openLbl) {
    openLbl.textContent = (spinMode === "open_target") ? "正在启动…" : ("启动 " + currentTargetName);
  }
  const bundleLbl = document.getElementById("loadBundleBtnLabel");
  if (bundleLbl) {
    bundleLbl.textContent = (spinMode === "bundle") ? "正在加载…" : "加载会话文件…";
  }

  const refreshBtn = document.getElementById("refreshBtn");
  const refreshLbl = document.getElementById("refreshBtnLabel");
  if (refreshBtn) {
    refreshBtn.classList.toggle("is-loading", Boolean(catalogLoading));
    refreshBtn.disabled = Boolean(busy);
  }
  if (refreshLbl) {
    refreshLbl.textContent = catalogLoading ? "刷新中…" : (refreshJustDone ? "已刷新" : "刷新");
  }

  ["sourceBrowser", "targetBrowser", "zenProfile"].forEach(function(id) {
    const el = document.getElementById(id);
    if (!el) return;
    const onlyDisabledPlaceholder = (el.options && el.options.length === 1 && el.options[0].disabled);
    el.disabled = Boolean(busy || onlyDisabledPlaceholder);
  });
  ["swapBrowsersBtn", "loadBundleBtn", "clearBundleBtn", "openTargetBtn"].forEach(function(id) {
    const el = document.getElementById(id);
    if (el) el.disabled = Boolean(busy || catalogLoading);
  });
  document.querySelectorAll(".profCheck").forEach(function(cb) {
    cb.disabled = Boolean(busy || (catalogLoading && catalogLoadingLocksProfiles));
  });
  const stripEl = document.getElementById("profilesStrip");
  if (stripEl) {
    stripEl.classList.toggle("is-loading", Boolean(catalogLoading && catalogLoadingLocksProfiles));
  }
  const inspEl = document.getElementById("inspectorPanel");
  if (inspEl) {
    inspEl.classList.toggle("is-catalog-loading", Boolean(catalogLoading));
    inspEl.setAttribute("aria-busy", catalogLoading ? "true" : "false");
  }
  const barEl = document.getElementById("catalogLoadingBar");
  const barTxtEl = document.getElementById("catalogLoadingText");
  if (barEl) barEl.hidden = !catalogLoading;
  if (barTxtEl && catalogLoadingTextVal) barTxtEl.textContent = catalogLoadingTextVal;

  syncTargetStatusBadge();
  updateSummaryBar();
}

function setBusy(state, mode) {
  busy = Boolean(state);
  activeBusyMode = busy
    ? ((mode === true) ? "dry" : (mode === false ? "import" : (mode || "none")))
    : "none";
  syncControlsState();
}

function confirmTargetQuitIfNeeded(actionText) {
  const autoQuit = document.getElementById("autoQuitZen").checked;
  if (!currentTargetRunning || !autoQuit) return true;
  if (currentViewerId && currentTargetId === currentViewerId) {
    return window.confirm(
      "目标浏览器「" + currentTargetName + "」正是当前打开本页面的浏览器。\n\n" +
      "确认后将短暂关闭当前浏览器以安全" + actionText + "，完成后会自动重启并恢复结果报告页面。是否继续？"
    );
  }
  return window.confirm(
    "目标浏览器「" + currentTargetName + "」正在后台运行。\n\n" +
    "确认后将自动关闭该浏览器完成" + actionText + "，并在完成后自动重启（不影响当前窗口）。是否继续？"
  );
}

function markPendingSelfJob(jobId) {
  if (!jobId) return;
  try { sessionStorage.setItem("bs_pending_job_id", jobId); } catch (e) {}
  try { localStorage.setItem("bs_last_pending_job", JSON.stringify({ id: jobId, ts: Date.now() })); } catch (e) {}
}

function clearPendingSelfJob(jobId) {
  try { sessionStorage.removeItem("bs_pending_job_id"); } catch (e) {}
  try {
    if (jobId) localStorage.setItem("bs_consumed_job_id", jobId);
    localStorage.removeItem("bs_last_pending_job");
  } catch (e) {}
}

async function pollLiveSelfJobUntilExitOrDone(jobId, fallbackSiteCount) {
  markPendingSelfJob(jobId);
  for (let i = 0; i < 120; i++) {
    await new Promise(function(r) { setTimeout(r, 350); });
    let st = null;
    try {
      st = await api("/api/job_status", { job_id: jobId });
    } catch (e) {
      if (e && e.code === "csrf_expired") {
        clearPendingSelfJob(jobId);
        setBusy(false, "none");
        showNotice("error", e.message || "本地工作台服务已热更新，请刷新当前页面。");
        return;
      }
      continue;
    }
    if (!st || st.status === "running") continue;
    clearPendingSelfJob(jobId);
    if (st.status === "not_found") {
      setBusy(false, "none");
      return;
    }
    if (st.status === "error") {
      setBusy(false, "none");
      showNotice("error", st.error || "执行失败。");
      return;
    }
    if (st.kind === "import" && st.report) {
      await refreshAll(
        st.target_profile || document.getElementById("zenProfile").value,
        st.source_browser || currentSourceId || null,
        st.target_browser || currentTargetId || null,
        { reason: "迁移完成，正在同步最新目录状态…", badgeText: "正在同步结果…", keepNotice: true }
      );
      const tName = st.target_name || currentTargetName;
      const rNote = st.report.target_relaunched ? ("，已自动重启 " + tName) : "";
      const eCnt = st.ext_count || ((st.report.extension_results || []).length);
      const sCnt = st.site_count != null ? st.site_count : (fallbackSiteCount || 0);
      const scopeDesc = (sCnt > 0 && eCnt > 0) ? (sCnt + " 个站点与 " + eCnt + " 个拓展/配置") : (eCnt > 0 ? (eCnt + " 个拓展及配置") : (sCnt + " 个站点会话"));
      showNotice("ok", "迁移完成：所选 " + scopeDesc + " 已写入并通过完整性自检" + rNote + "。");
      renderReportPanel(st.report, sCnt, eCnt);
    } else if (st.kind === "rollback") {
      await refreshAll(
        st.target_profile || document.getElementById("zenProfile").value,
        currentSourceId || null,
        st.target_browser || currentTargetId || null,
        { reason: "回滚完成，正在同步最新目录状态…", badgeText: "正在同步结果…", keepNotice: true, dismissReport: true }
      );
      const tName = st.target_name || currentTargetName;
      const rbNote = st.target_relaunched ? ("（已自动重启 " + tName + "）") : "";
      showNotice("ok", "已无损恢复至最近备份: " + (st.restored_from || "") + rbNote);
    }
    setBusy(false, "none");
    return;
  }
  clearPendingSelfJob(jobId);
  setBusy(false, "none");
  showNotice("warn", "等待后台任务响应超时，请点击右上角「刷新」确认迁移状态。");
}

async function executeMigration(dryRun) {
  if (busy || catalogLoading) return;
  const profs = getCheckedProfiles();
  if (!profs.length) { showNotice("warn", "请至少勾选一个来源配置。"); return; }
  const hideTrkMig = document.getElementById("hideTrackers").checked;
  const chosen = allSites.filter(function(s) {
    if (hideTrkMig && s.is_tracker_domain) return false;
    return selectedDomains.has(s.base_domain) && usableCountsForSite(s).total > 0;
  }).map(function(s) { return s.base_domain; });
  const incExtFlag = document.getElementById("includeExtensions").checked;
  const chosenExts = incExtFlag
    ? allExtensions.filter(function(e) { return e.can_migrate && selectedExtIds.has(e.ext_key); }).map(function(e) { return e.ext_key; })
    : [];
  const hasSites = chosen.length > 0;
  const hasExts = chosenExts.length > 0;
  if (!hasSites && !hasExts) {
    showNotice("warn", "请至少勾选一个有效站点或可迁移的拓展。");
    return;
  }
  const scopeLabel = (hasSites && hasExts)
    ? (chosen.length + " 个站点与 " + chosenExts.length + " 个拓展/配置")
    : (hasExts ? (chosenExts.length + " 个拓展及配置") : (chosen.length + " 个站点的 Cookie 与 Local Storage"));
  if (!dryRun && !confirmTargetQuitIfNeeded("写入所选 " + scopeLabel)) return;

  setBusy(true, dryRun);
  showNotice("warn", dryRun
    ? ("正在预演所选 " + scopeLabel + " 的映射与兼容性校验…")
    : ("正在创建 SHA-256 快照备份并迁移所选 " + scopeLabel + "…"));

  let awaitingSelfRelaunch = false;
  try {
    const rep = await api("/api/import", {
      dry_run: dryRun,
      bundle_data: loadedBundleData,
      source_browser: loadedBundleData ? null : (currentSourceId || null),
      target_browser: currentTargetId || null,
      zen_profile: document.getElementById("zenProfile").value,
      arc_profiles: profs,
      selected_base_domains: chosen,
      conflict_policy: document.getElementById("conflictPolicy").value,
      include_cookies: hasSites,
      include_session: document.getElementById("includeSession").checked,
      include_local_storage: hasSites && document.getElementById("includeLocalStorage").checked,
      include_extensions: hasExts,
      selected_extension_ids: chosenExts,
      install_missing_extensions: document.getElementById("installMissingExt").checked,
      strip_waf_cookies: document.getElementById("stripWafCookies").checked,
      auto_link_sso: document.getElementById("autoLinkSso").checked,
      quit_zen: document.getElementById("autoQuitZen").checked,
      partitioned_mode: document.getElementById("convertPartitioned").checked ? "convert" : "skip"
    });
    const tgtLabel = currentTargetName;
    if (rep && rep.deferred_self_relaunch) {
      awaitingSelfRelaunch = true;
      showNotice("warn", "正在安全关闭并自动重启当前浏览器 (" + (rep.target_name || tgtLabel) + ")，迁移完成后将自动恢复结果报告页面…");
      pollLiveSelfJobUntilExitOrDone(rep.job_id, chosen.length);
      return;
    }
    const relaunchNote = (!dryRun && rep.target_relaunched) ? ("，已自动重启 " + tgtLabel) : "";
    if (!dryRun) {
      await refreshAll(document.getElementById("zenProfile").value, currentSourceId, currentTargetId, {
        reason: "写入完成，正在校验并刷新 " + tgtLabel + " 最新收录状态…",
        badgeText: "正在刷新状态…",
        keepNotice: true
      });
    }
    showNotice("ok", dryRun
      ? ("模拟预演完成：共校验 " + scopeLabel + "，未改动任何目标浏览器本地文件。")
      : ("迁移完成：所选 " + scopeLabel + " 已写入并通过完整性自检" + relaunchNote + "。"));
    renderReportPanel(rep, chosen.length, chosenExts.length);
  } catch (err) {
    showNotice("error", err.message);
  } finally {
    if (!awaitingSelfRelaunch) setBusy(false, "none");
  }
}

function resetRollbackButton() {
  rollbackArmed = false;
  if (rollbackTimer) { clearTimeout(rollbackTimer); rollbackTimer = null; }
  const btn = document.getElementById("btnRollback");
  const lbl = document.getElementById("btnRollbackLabel");
  if (lbl && !(busy && activeBusyMode === "rollback")) lbl.textContent = "回滚上次备份";
  if (btn) btn.classList.remove("btn-danger-armed");
}

async function handleRollbackClick() {
  if (busy || catalogLoading) return;
  if (!rollbackArmed) {
    rollbackArmed = true;
    const btn = document.getElementById("btnRollback");
    const lbl = document.getElementById("btnRollbackLabel");
    if (lbl) lbl.textContent = "再次点击确认回滚";
    btn.classList.add("btn-danger-armed");
    rollbackTimer = setTimeout(resetRollbackButton, 4000);
    return;
  }
  resetRollbackButton();
  if (!confirmTargetQuitIfNeeded("回滚上次备份")) return;
  setBusy(true, "rollback");
  showNotice("warn", "正在从最近备份恢复 " + currentTargetName + " 的会话与拓展数据…");
  let awaitingSelfRelaunch = false;
  try {
    const tgtLabel = currentTargetName;
    const res = await api("/api/rollback", {
      target_browser: currentTargetId || null,
      zen_profile: document.getElementById("zenProfile").value,
      quit_zen: document.getElementById("autoQuitZen").checked
    });
    if (res && res.deferred_self_relaunch) {
      awaitingSelfRelaunch = true;
      showNotice("warn", "正在安全关闭并自动重启当前浏览器 (" + (res.target_name || tgtLabel) + ")，回滚完成后将自动恢复页面…");
      pollLiveSelfJobUntilExitOrDone(res.job_id, 0);
      return;
    }
    const rbNote = res.target_relaunched ? ("（已自动重启 " + tgtLabel + "）") : "";
    await refreshAll(document.getElementById("zenProfile").value, currentSourceId, currentTargetId, {
      reason: "回滚完成，正在重新扫描 " + tgtLabel + " 最新状态…",
      badgeText: "正在校验回滚…",
      keepNotice: true,
      dismissReport: true
    });
    showNotice("ok", "已无损恢复至最近备份: " + res.restored_from + rbNote);
  } catch (err) {
    showNotice("error", err.message);
  } finally {
    if (!awaitingSelfRelaunch) setBusy(false, "none");
  }
}

function renderReportPanel(rep, siteCount, extCount) {
  const panel = document.getElementById("reportPanel");
  const title = document.getElementById("reportTitle");
  const body = document.getElementById("reportBody");
  const openBtn = document.getElementById("openTargetBtn");
  const guideBtn = document.getElementById("openExtGuideBtn");
  panel.hidden = false;
  const relaunchTag = (!rep.dry_run && rep.target_relaunched) ? (" · 已自动重启 " + currentTargetName) : "";
  const extRes = rep.extension_results || [];
  const effExtCnt = (extCount != null ? extCount : extRes.length);
  const scopeTitle = (siteCount > 0 && effExtCnt > 0)
    ? (siteCount + " 个站点 + " + effExtCnt + " 个拓展")
    : (effExtCnt > 0 ? (effExtCnt + " 个拓展与配置") : (siteCount + " 个站点"));
  title.textContent = (rep.dry_run ? "模拟预演报告" : "导入执行报告") + " · " + scopeTitle + relaunchTag;
  if (openBtn) {
    const openLbl = document.getElementById("openTargetBtnLabel");
    if (openLbl) openLbl.textContent = "启动 " + currentTargetName;
    openBtn.hidden = Boolean(rep.dry_run || rep.target_relaunched || currentTargetRunning);
    openBtn.disabled = Boolean(busy || catalogLoading);
  }
  if (guideBtn) {
    guideBtn.hidden = !Boolean(!rep.dry_run && rep.has_extension_guide);
  }
  const t = rep.totals || {};
  const extInst = t.extensions_installed || 0;
  const extUpd = t.extensions_updated || 0;
  const extKeys = t.ext_storage_keys_written || 0;
  const extIdb = t.ext_idb_items_written || 0;
  const showExtBoxes = (effExtCnt > 0 || extInst > 0 || extUpd > 0 || extKeys > 0 || extIdb > 0);
  const extBoxesHtml = showExtBoxes ? (
    '<div class="metric-box"><div class="metric-label">拓展直装 / 已装对齐</div><div class="metric-val mono">+' + extInst + ' / ~' + extUpd + '</div></div>' +
    '<div class="metric-box"><div class="metric-label">拓展配置键 / 脚本样式</div><div class="metric-val mono">' + extKeys + ' 键 / ' + extIdb + ' 项</div></div>'
  ) : '';
  const extChipsHtml = extRes.length ? (
    '<div class="chip-list" style="max-height:72px;">' +
      extRes.map(function(r) {
        const stTag = r.status === "installed" ? "新装" : (r.status === "updated" ? "同步" : "跳过");
        return '<span class="key-chip mono is-auth">' + esc(r.name) + ' (' + stTag + ': ' + (r.keys_written || 0) + '键' + (r.idb_written ? ('/' + r.idb_written + '项') : '') + ')</span>';
      }).join("") +
    '</div>'
  ) : '';
  body.innerHTML =
    '<div class="metrics-strip">' +
      '<div class="metric-box"><div class="metric-label">Cookie 新增 / 覆盖</div><div class="metric-val mono">+' + (t.added || 0) + ' / ~' + (t.updated || 0) + '</div></div>' +
      '<div class="metric-box"><div class="metric-label">清理冲突旧残余 Cookie</div><div class="metric-val mono">' + (t.purged_stale || 0) + '</div></div>' +
      '<div class="metric-box"><div class="metric-label">Local Storage 写入源</div><div class="metric-val mono">' + (t.ls_origins_written || 0) + ' 个源</div></div>' +
      '<div class="metric-box"><div class="metric-label">Firebase IDB 鉴权写入</div><div class="metric-val mono">' + (t.idb_origins_written || 0) + ' 源 (' + (t.idb_records_written || 0) + ' 项)</div></div>' +
      extBoxesHtml +
      '<div class="metric-box"><div class="metric-label">目标库当前有效 Cookie</div><div class="metric-val mono">' + (rep.verified_target_total != null ? esc(String(rep.verified_target_total)) : "未改动/预演") + '</div></div>' +
    '</div>' +
    extChipsHtml +
    (rep.backup_dir ? ('<div class="cell-sub mono" style="margin-left:0;overflow-wrap:anywhere;word-break:break-all;">备份位置: ' + esc(rep.backup_dir) + '</div>') : '');
  if (window.innerWidth <= 768 || window.innerHeight < 640) {
    panel.scrollIntoView({ behavior: "smooth", block: "nearest" });
  }
}

function syncMappingDrawerToggle() {
  const dr = document.getElementById("mappingDrawer");
  const btn = document.getElementById("toggleMappingBtn");
  if (!dr || !btn) return;
  const isOpen = !dr.hidden;
  btn.classList.toggle("is-active", isOpen);
  btn.setAttribute("aria-expanded", isOpen ? "true" : "false");
  btn.textContent = isOpen ? "收起映射" : "映射详情";
}

document.getElementById("refreshBtn").addEventListener("click", async function() {
  if (busy) return;
  const ok = await refreshAll(
    document.getElementById("zenProfile").value,
    desiredSourceId || currentSourceId || undefined,
    desiredTargetId || currentTargetId || undefined,
    {
      reason: "正在重新扫描本机浏览器会话、配置与运行状态…",
      badgeText: "正在刷新…",
      forceRefresh: true,
      clearOnFailure: false
    }
  );
  if (ok && !catalogLoading) {
    refreshJustDone = true;
    syncControlsState();
    refreshFeedbackTimer = setTimeout(function() {
      refreshJustDone = false;
      refreshFeedbackTimer = null;
      syncControlsState();
    }, 1200);
  }
});
document.getElementById("sourceBrowser").addEventListener("change", function(e) {
  if (busy) return;
  const rawVal = e.target.value;
  if (rawVal !== "__bundle__") { loadedBundleData = null; loadedBundleName = ""; }
  initializedSelection = false;
  initializedExtSelection = false;
  const prevSrc = desiredSourceId || currentSourceId;
  const prevTgt = desiredTargetId || currentTargetId;
  const nextSrc = rawVal === "__bundle__" ? null : rawVal;
  const tgtAutoSwapped = Boolean(nextSrc && nextSrc === prevTgt);
  const nextTgt = tgtAutoSwapped
    ? ((prevSrc && prevSrc !== "__bundle__" && prevSrc !== nextSrc) ? prevSrc : null)
    : prevTgt;
  if (tgtAutoSwapped && nextTgt) setSelectValueIfPresent("targetBrowser", nextTgt);
  desiredSourceId = rawVal === "__bundle__" ? "__bundle__" : (nextSrc || "");
  if (nextTgt) desiredTargetId = nextTgt;
  const keepProf = (!tgtAutoSwapped && nextTgt && nextTgt === currentTargetId) ? document.getElementById("zenProfile").value : null;
  const srcNamePreview = lookupBrowserLabelById(rawVal, "所选来源");
  const tgtNamePreview = lookupBrowserLabelById(nextTgt || prevTgt, currentTargetName);
  if (nextSrc && isPersistableBrowserId(nextSrc)) {
    lastLocalSourceId = nextSrc;
    writeSavedBrowserRoute(nextSrc, nextTgt || "", srcNamePreview, nextTgt ? tgtNamePreview : "");
  }
  refreshAll(keepProf, nextSrc, nextTgt, {
    reason: "正在切换来源浏览器并扫描 " + srcNamePreview + (tgtNamePreview ? (" → " + tgtNamePreview) : "") + "…",
    badgeText: "正在切换来源…",
    dismissReport: true,
    resetRollback: true,
    clearExpanded: true,
    resetProfilesStrip: true,
    profilesPlaceholder: "正在读取 " + srcNamePreview + " 配置…",
    resetTargetProfiles: tgtAutoSwapped,
    clearOnFailure: true
  });
});
document.getElementById("targetBrowser").addEventListener("change", function(e) {
  if (busy) return;
  const nextTgt = e.target.value;
  const prevSrc = desiredSourceId || currentSourceId;
  const prevTgt = desiredTargetId || currentTargetId;
  const srcAutoSwapped = Boolean(!loadedBundleData && nextTgt && nextTgt === prevSrc);
  const nextSrc = srcAutoSwapped
    ? (prevTgt && prevTgt !== nextTgt ? prevTgt : null)
    : (loadedBundleData ? null : prevSrc);
  if (srcAutoSwapped) {
    initializedSelection = false;
    initializedExtSelection = false;
    if (nextSrc) setSelectValueIfPresent("sourceBrowser", nextSrc);
  }
  desiredTargetId = nextTgt || "";
  if (!loadedBundleData && nextSrc) desiredSourceId = nextSrc;
  const srcNamePreview = loadedBundleData
    ? lookupBrowserLabelById("__bundle__", "会话包")
    : lookupBrowserLabelById(nextSrc || prevSrc, currentSourceName);
  const tgtNamePreview = lookupBrowserLabelById(nextTgt, "所选目标");
  if (isPersistableBrowserId(nextTgt)) {
    if (!loadedBundleData && isPersistableBrowserId(nextSrc)) {
      lastLocalSourceId = nextSrc;
    }
    const saveSrc = (!loadedBundleData && isPersistableBrowserId(nextSrc))
      ? nextSrc
      : ((isPersistableBrowserId(lastLocalSourceId) && lastLocalSourceId !== nextTgt) ? lastLocalSourceId : "");
    writeSavedBrowserRoute(
      saveSrc,
      nextTgt,
      saveSrc ? lookupBrowserLabelById(saveSrc, "") : "",
      tgtNamePreview
    );
  }
  refreshAll(null, nextSrc, nextTgt, {
    reason: "正在切换目标浏览器并对比 " + (srcNamePreview ? (srcNamePreview + " → ") : "") + tgtNamePreview + " 状态…",
    badgeText: "正在切换目标…",
    dismissReport: true,
    resetRollback: true,
    clearExpanded: srcAutoSwapped,
    resetProfilesStrip: srcAutoSwapped,
    profilesPlaceholder: srcAutoSwapped ? ("正在读取 " + srcNamePreview + " 配置…") : "",
    resetTargetProfiles: true,
    clearOnFailure: true
  });
});
document.getElementById("zenProfile").addEventListener("change", function(e) {
  if (busy) return;
  const profSel = e.target;
  saveTargetProfileForBrowser(desiredTargetId || currentTargetId, profSel.value);
  const optTxt = (profSel.options && profSel.selectedIndex >= 0) ? (profSel.options[profSel.selectedIndex].textContent || "") : "";
  const shortProf = optTxt.split(" · ")[0] || "所选配置";
  refreshAll(
    profSel.value,
    loadedBundleData ? null : (desiredSourceId || currentSourceId),
    desiredTargetId || currentTargetId,
    {
      reason: "正在切换目标配置「" + shortProf + "」并重新对比状态…",
      badgeText: "正在切换配置…",
      dismissReport: true,
      resetRollback: true,
      clearOnFailure: true
    }
  );
});
document.getElementById("themeToggleBtn").addEventListener("click", function() {
  const cur = document.documentElement.getAttribute("data-theme") === "dark" ? "dark" : "light";
  const next = cur === "dark" ? "light" : "dark";
  document.documentElement.setAttribute("data-theme", next);
  try { localStorage.setItem("arc2zen_theme", next); } catch (e) {}
});
document.getElementById("noticeCloseBtn").addEventListener("click", function() { showNotice("", ""); });
document.getElementById("toggleMappingBtn").addEventListener("click", function() {
  const dr = document.getElementById("mappingDrawer");
  dr.hidden = !dr.hidden;
  syncMappingDrawerToggle();
});
document.getElementById("closeReportBtn").addEventListener("click", function() {
  document.getElementById("reportPanel").hidden = true;
});
document.getElementById("openExtGuideBtn").addEventListener("click", function() {
  window.open("/extensions-guide", "_blank");
});
document.getElementById("openTargetBtn").addEventListener("click", async function() {
  if (busy || catalogLoading) return;
  setBusy(true, "open_target");
  showNotice("warn", "正在启动 " + currentTargetName + " 并同步运行状态…");
  try {
    const res = await api("/api/open_target", {
      target_browser: currentTargetId || null,
      zen_profile: document.getElementById("zenProfile").value
    });
    const launchedName = res.browser_name || currentTargetName;
    await refreshAll(document.getElementById("zenProfile").value, currentSourceId, currentTargetId, {
      reason: "正在确认 " + launchedName + " 运行状态…",
      badgeText: "正在确认启动…",
      keepNotice: true
    });
    document.getElementById("openTargetBtn").hidden = true;
    showNotice("ok", "已启动 " + launchedName + "。");
  } catch (err) {
    showNotice("error", err.message);
  } finally {
    setBusy(false, "none");
  }
});

document.getElementById("conflictPolicy").addEventListener("change", saveWorkbenchControlsToPrefs);
document.getElementById("autoQuitZen").addEventListener("change", saveWorkbenchControlsToPrefs);
document.getElementById("installMissingExt").addEventListener("change", saveWorkbenchControlsToPrefs);
document.getElementById("autoLinkSso").addEventListener("change", function() {
  saveWorkbenchControlsToPrefs();
  updateSummaryBar();
});

["includeLocalStorage", "includeSession", "stripWafCookies", "convertPartitioned", "hideTrackers"].forEach(function(id) {
  document.getElementById(id).addEventListener("change", function() {
    lastClickedIdx = -1;
    saveWorkbenchControlsToPrefs();
    renderSitesTable();
  });
});
document.getElementById("includeExtensions").addEventListener("change", function() {
  saveWorkbenchControlsToPrefs();
  renderExtensionsTable();
  updateSummaryBar();
});
document.getElementById("viewModeTabs").addEventListener("click", function(e) {
  const btn = e.target.closest(".seg-btn");
  if (!btn || !btn.dataset.view) return;
  setViewMode(btn.dataset.view);
});
document.getElementById("siteSearch").addEventListener("input", function() {
  lastClickedIdx = -1;
  renderSitesTable();
});
document.getElementById("searchClearBtn").addEventListener("click", function() {
  document.getElementById("siteSearch").value = "";
  lastClickedIdx = -1;
  renderSitesTable();
});
document.getElementById("siteSort").addEventListener("change", function() {
  lastClickedIdx = -1;
  renderSitesTable();
});

document.getElementById("filterTabs").addEventListener("click", function(e) {
  const btn = e.target.closest(".seg-btn");
  if (!btn) return;
  activeTab = btn.dataset.tab;
  lastClickedIdx = -1;
  document.querySelectorAll("#filterTabs .seg-btn").forEach(function(b) {
    b.classList.toggle("is-active", b === btn);
  });
  renderSitesTable();
});

document.querySelectorAll("[data-preset]").forEach(function(btn) {
  btn.addEventListener("click", function() {
    if (busy || catalogLoading) return;
    const mode = btn.dataset.preset;
    selectedDomains.clear();
    if (mode === "auth") {
      allSites.forEach(function(s) {
        if (s.has_auth_signal && !s.is_tracker_domain && usableCountsForSite(s).total > 0) {
          toggleDomainWithSso(s.base_domain, true);
        }
      });
    } else if (mode === "ls") {
      allSites.forEach(function(s) {
        if (usableCountsForSite(s).ls > 0 && !s.is_tracker_domain && usableCountsForSite(s).total > 0) {
          toggleDomainWithSso(s.base_domain, true);
        }
      });
    } else if (mode === "missing") {
      allSites.forEach(function(s) {
        if (isSiteMissingOnTarget(s) && !s.is_tracker_domain && usableCountsForSite(s).total > 0) {
          toggleDomainWithSso(s.base_domain, true);
        }
      });
    }
    renderSitesTable();
  });
});

document.getElementById("btnSelectVis").addEventListener("click", function() {
  if (busy || catalogLoading) return;
  visibleList.forEach(function(s) { toggleDomainWithSso(s.base_domain, true); });
  renderSitesTable();
});
document.getElementById("btnInvertVis").addEventListener("click", function() {
  if (busy || catalogLoading) return;
  const toEnable = [];
  const toDisable = [];
  visibleList.forEach(function(s) {
    if (selectedDomains.has(s.base_domain)) toDisable.push(s.base_domain);
    else toEnable.push(s.base_domain);
  });
  const disabledSet = new Set(toDisable);
  toDisable.forEach(function(bd) { selectedDomains.delete(bd); });
  const linkSso = document.getElementById("autoLinkSso").checked;
  const hideTrk = document.getElementById("hideTrackers").checked;
  toEnable.forEach(function(bd) {
    selectedDomains.add(bd);
    if (linkSso) {
      const entry = allSites.find(function(x) { return x.base_domain === bd; });
      if (entry && (entry.sso_linked_domains || []).length) {
        entry.sso_linked_domains.forEach(function(peer) {
          if (!disabledSet.has(peer)) {
            const pe = allSites.find(function(x) { return x.base_domain === peer; });
            if (pe && !(hideTrk && pe.is_tracker_domain) && usableCountsForSite(pe).total > 0) {
              selectedDomains.add(peer);
            }
          }
        });
      }
    }
  });
  renderSitesTable();
});
document.getElementById("masterCheck").addEventListener("change", function(e) {
  if (busy || catalogLoading) return;
  visibleList.forEach(function(s) {
    toggleDomainWithSso(s.base_domain, Boolean(e.target.checked));
  });
  renderSitesTable();
});

document.getElementById("sitesBody").addEventListener("click", function(e) {
  if (busy || catalogLoading) return;
  const disc = e.target.closest("[data-disclose]");
  if (disc) {
    e.stopPropagation();
    const bd = disc.getAttribute("data-disclose");
    if (expandedDomains.has(bd)) expandedDomains.delete(bd); else expandedDomains.add(bd);
    renderSitesTable();
    return;
  }
  const cb = e.target.closest(".row-cb");
  if (cb) {
    e.stopPropagation();
    applyRangeSelection(Number(cb.dataset.idx), cb.checked, e.shiftKey);
    return;
  }
  const row = e.target.closest(".site-row");
  if (row) {
    const idx = Number(row.dataset.idx);
    const bd = visibleList[idx].base_domain;
    applyRangeSelection(idx, !selectedDomains.has(bd), e.shiftKey);
  }
});

document.getElementById("extSearch").addEventListener("input", function() {
  lastClickedExtIdx = -1;
  renderExtensionsTable();
});
document.getElementById("extSearchClearBtn").addEventListener("click", function() {
  document.getElementById("extSearch").value = "";
  lastClickedExtIdx = -1;
  renderExtensionsTable();
});
document.getElementById("extSort").addEventListener("change", function() {
  lastClickedExtIdx = -1;
  renderExtensionsTable();
});
document.getElementById("extFilterTabs").addEventListener("click", function(e) {
  const btn = e.target.closest(".seg-btn");
  if (!btn) return;
  activeExtTab = btn.dataset.extTab || "all";
  lastClickedExtIdx = -1;
  document.querySelectorAll("#extFilterTabs .seg-btn").forEach(function(b) {
    b.classList.toggle("is-active", b === btn);
  });
  renderExtensionsTable();
});
document.querySelectorAll("[data-ext-preset]").forEach(function(btn) {
  btn.addEventListener("click", function() {
    if (busy || catalogLoading) return;
    const mode = btn.dataset.extPreset;
    if (mode !== "none" && !document.getElementById("includeExtensions").checked) {
      document.getElementById("includeExtensions").checked = true;
      saveWorkbenchControlsToPrefs();
    }
    if (mode === "none") selectedExtIds.clear();
    else if (mode === "all_mig") selectedExtIds = new Set(allExtensions.filter(function(e) { return e.can_migrate; }).map(function(e) { return e.ext_key; }));
    else if (mode === "cfg") selectedExtIds = new Set(allExtensions.filter(function(e) { return e.can_migrate && e.has_config; }).map(function(e) { return e.ext_key; }));
    else if (mode === "missing") selectedExtIds = new Set(allExtensions.filter(function(e) { return e.can_migrate && !e.target_installed; }).map(function(e) { return e.ext_key; }));
    else if (mode === "enabled") selectedExtIds = new Set(allExtensions.filter(function(e) { return e.can_migrate && e.enabled; }).map(function(e) { return e.ext_key; }));
    else if (mode === "disabled") selectedExtIds = new Set(allExtensions.filter(function(e) { return e.can_migrate && !e.enabled; }).map(function(e) { return e.ext_key; }));
    renderExtensionsTable();
  });
});
document.getElementById("btnExtSelectVis").addEventListener("click", function() {
  if (busy || catalogLoading) return;
  if (!document.getElementById("includeExtensions").checked) {
    document.getElementById("includeExtensions").checked = true;
    saveWorkbenchControlsToPrefs();
  }
  visibleExtList.forEach(function(e) { if (e.can_migrate) selectedExtIds.add(e.ext_key); });
  renderExtensionsTable();
});
document.getElementById("btnExtInvertVis").addEventListener("click", function() {
  if (busy || catalogLoading) return;
  if (!document.getElementById("includeExtensions").checked) {
    document.getElementById("includeExtensions").checked = true;
    saveWorkbenchControlsToPrefs();
  }
  visibleExtList.forEach(function(e) {
    if (!e.can_migrate) return;
    if (selectedExtIds.has(e.ext_key)) selectedExtIds.delete(e.ext_key);
    else selectedExtIds.add(e.ext_key);
  });
  renderExtensionsTable();
});
document.getElementById("extMasterCheck").addEventListener("change", function(e) {
  if (busy || catalogLoading) return;
  if (e.target.checked && !document.getElementById("includeExtensions").checked) {
    document.getElementById("includeExtensions").checked = true;
    saveWorkbenchControlsToPrefs();
  }
  visibleExtList.forEach(function(ext) {
    if (!ext.can_migrate) return;
    if (e.target.checked) selectedExtIds.add(ext.ext_key);
    else selectedExtIds.delete(ext.ext_key);
  });
  renderExtensionsTable();
});
document.getElementById("extsBody").addEventListener("click", function(e) {
  if (busy || catalogLoading) return;
  const disc = e.target.closest("[data-ext-disclose]");
  if (disc) {
    e.stopPropagation();
    const ek = disc.getAttribute("data-ext-disclose");
    if (expandedExtIds.has(ek)) expandedExtIds.delete(ek); else expandedExtIds.add(ek);
    renderExtensionsTable();
    return;
  }
  const cb = e.target.closest(".ext-row-cb");
  if (cb) {
    e.stopPropagation();
    if (cb.disabled) return;
    applyExtRangeSelection(Number(cb.dataset.extIdx), cb.checked, e.shiftKey);
    return;
  }
  const row = e.target.closest("tr[data-ext-idx]");
  if (row) {
    const idx = Number(row.dataset.extIdx);
    const ext = visibleExtList[idx];
    if (!ext || !ext.can_migrate) return;
    applyExtRangeSelection(idx, !selectedExtIds.has(ext.ext_key), e.shiftKey);
  }
});

document.addEventListener("keydown", function(e) {
  const tag = (document.activeElement && document.activeElement.tagName) || "";
  if (e.key === "/" && tag !== "INPUT" && tag !== "SELECT" && tag !== "TEXTAREA") {
    e.preventDefault();
    document.getElementById(activeView === "extensions" ? "extSearch" : "siteSearch").focus();
  } else if (e.key === "Escape" && document.activeElement === document.getElementById("siteSearch")) {
    document.getElementById("siteSearch").value = "";
    document.getElementById("siteSearch").blur();
    lastClickedIdx = -1;
    renderSitesTable();
  } else if (e.key === "Escape" && document.activeElement === document.getElementById("extSearch")) {
    document.getElementById("extSearch").value = "";
    document.getElementById("extSearch").blur();
    lastClickedExtIdx = -1;
    renderExtensionsTable();
  }
});

document.getElementById("btnDryRun").addEventListener("click", function() { executeMigration(true); });
document.getElementById("btnImport").addEventListener("click", function() { executeMigration(false); });
document.getElementById("btnRollback").addEventListener("click", handleRollbackClick);

document.getElementById("swapBrowsersBtn").addEventListener("click", function() {
  if (busy || catalogLoading) return;
  const baseSrcId = desiredSourceId || currentSourceId;
  const prevSrc = (loadedBundleData || baseSrcId === "__bundle__") ? lastLocalSourceId : baseSrcId;
  const prevTgt = desiredTargetId || currentTargetId;
  if (loadedBundleData) { loadedBundleData = null; loadedBundleName = ""; }
  if (!prevTgt) return;
  initializedSelection = false;
  initializedExtSelection = false;
  const nextTgt = (prevSrc && prevSrc !== prevTgt) ? prevSrc : null;
  setSelectValueIfPresent("sourceBrowser", prevTgt);
  if (nextTgt) setSelectValueIfPresent("targetBrowser", nextTgt);
  desiredSourceId = prevTgt;
  if (nextTgt) desiredTargetId = nextTgt;
  const newSrcLabel = lookupBrowserLabelById(prevTgt, currentTargetName);
  const newTgtLabel = lookupBrowserLabelById(nextTgt, currentSourceName);
  if (isPersistableBrowserId(prevTgt)) {
    lastLocalSourceId = prevTgt;
    writeSavedBrowserRoute(prevTgt, nextTgt || "", newSrcLabel, nextTgt ? newTgtLabel : "");
  }
  refreshAll(null, prevTgt, nextTgt, {
    reason: "正在互换来源与目标浏览器 (" + newSrcLabel + (newTgtLabel ? (" → " + newTgtLabel) : "") + ")…",
    badgeText: "正在互换方向…",
    dismissReport: true,
    resetRollback: true,
    clearExpanded: true,
    resetProfilesStrip: true,
    profilesPlaceholder: "正在读取 " + newSrcLabel + " 配置…",
    resetTargetProfiles: true,
    clearOnFailure: true
  });
});
document.getElementById("loadBundleBtn").addEventListener("click", function() {
  if (busy || catalogLoading) return;
  document.getElementById("bundleFileInput").click();
});
document.getElementById("clearBundleBtn").addEventListener("click", async function() {
  if (busy || catalogLoading) return;
  const prevSnap = [loadedBundleData, loadedBundleName, currentSourceId, currentSourceName, desiredSourceId, initializedSelection, initializedExtSelection, (document.getElementById("sourceBrowser") || {}).value || "", (document.getElementById("clearBundleBtn") || {}).hidden];
  loadedBundleData = null;
  loadedBundleName = "";
  const keepTgt = desiredTargetId || currentTargetId || null;
  const restoredSrc = (lastLocalSourceId && lastLocalSourceId !== keepTgt) ? lastLocalSourceId : null;
  currentSourceId = restoredSrc || "";
  desiredSourceId = currentSourceId;
  if (restoredSrc) setSelectValueIfPresent("sourceBrowser", restoredSrc);
  initializedSelection = false;
  initializedExtSelection = false;
  const restoredLabel = lookupBrowserLabelById(restoredSrc, "本地浏览器");
  const ok = await refreshAll(keepTgt ? document.getElementById("zenProfile").value : null, restoredSrc, keepTgt, {
    reason: "正在切回本地来源浏览器" + (restoredSrc ? (" (" + restoredLabel + ")") : "") + "并重新扫描…",
    badgeText: "正在切回本地…",
    dismissReport: true,
    resetRollback: true,
    clearExpanded: true,
    resetProfilesStrip: true,
    profilesPlaceholder: "正在读取本地浏览器配置…",
    clearOnFailure: true
  });
  if (ok) {
    if ((restoredSrc && isPersistableBrowserId(restoredSrc)) || (keepTgt && isPersistableBrowserId(keepTgt))) {
      writeSavedBrowserRoute(restoredSrc || "", keepTgt || "", restoredSrc ? restoredLabel : "", currentTargetName);
    }
  } else {
    loadedBundleData = prevSnap[0]; loadedBundleName = prevSnap[1];
    currentSourceId = prevSnap[2]; currentSourceName = prevSnap[3];
    desiredSourceId = prevSnap[4]; initializedSelection = prevSnap[5]; initializedExtSelection = prevSnap[6];
    if (prevSnap[7]) setSelectValueIfPresent("sourceBrowser", prevSnap[7]);
    const cbEl = document.getElementById("clearBundleBtn");
    if (cbEl) cbEl.hidden = Boolean(prevSnap[8]);
  }
});
function arrayBufferToBase64(buf) {
  const bytes = new Uint8Array(buf);
  const chunks = [];
  for (let i = 0; i < bytes.length; i += 32768) {
    chunks.push(String.fromCharCode.apply(null, bytes.subarray(i, i + 32768)));
  }
  return btoa(chunks.join(""));
}

document.getElementById("bundleFileInput").addEventListener("change", function(e) {
  const f = e.target.files && e.target.files[0];
  if (!f) return;
  if (busy) {
    e.target.value = "";
    return;
  }
  setBusy(true, "bundle");
  showNotice("warn", "正在读取会话文件: " + f.name + "…");
  const reader = new FileReader();
  reader.onerror = function() {
    setBusy(false, "none");
    e.target.value = "";
    showNotice("error", "读取会话文件失败：无法访问该本地文件。");
  };
  reader.onload = async function() {
    try {
      const buf = reader.result;
      const u8 = new Uint8Array(buf);
      const isEncryptedPsb = (
        u8.length >= 6 &&
        u8[0] === 0x50 && u8[1] === 0x53 && u8[2] === 0x42 &&
        u8[3] === 0x45 && u8[4] === 0x31 && u8[5] === 0x00
      );
      let parsed = null;
      if (isEncryptedPsb) {
        const pw = window.prompt("该会话文件受口令加密保护 (.psb)，请输入解密口令：", "");
        if (pw === null) {
          showNotice("", "");
          return;
        }
        showNotice("warn", "正在解密口令保护会话包 " + f.name + " (PBKDF2-SHA256)…");
        const decRes = await api("/api/decode_bundle", {
          raw_b64: arrayBufferToBase64(buf),
          passphrase: pw
        });
        parsed = decRes.bundle;
      } else {
        const txt = new TextDecoder("utf-8").decode(u8);
        parsed = JSON.parse(txt);
      }
      if (!parsed || parsed.format !== "browser-sessions-bundle") {
        throw new Error("不是有效的 browser-sessions 会话包 (.json / .psb)");
      }
      const prevBundleData = loadedBundleData;
      const prevBundleName = loadedBundleName;
      const prevCurSrc = currentSourceId;
      const prevCurSrcName = currentSourceName;
      const prevDesiredSrc = desiredSourceId;
      const prevInitSel = initializedSelection;
      const prevInitExt = initializedExtSelection;
      const prevSrcSelVal = (document.getElementById("sourceBrowser") || {}).value || "";
      const prevClearHide = Boolean((document.getElementById("clearBundleBtn") || {}).hidden);
      loadedBundleData = parsed;
      loadedBundleName = f.name;
      desiredSourceId = "__bundle__";
      initializedSelection = false;
      initializedExtSelection = false;
      const ok = await refreshAll(document.getElementById("zenProfile").value, null, desiredTargetId || currentTargetId, {
        reason: "正在加载会话包「" + f.name + "」并与 " + currentTargetName + " 对比…",
        badgeText: "正在解析会话包…",
        keepNotice: true,
        dismissReport: true,
        resetRollback: true,
        clearExpanded: true,
        resetProfilesStrip: false,
        clearOnFailure: false
      });
      if (ok) {
        showNotice("ok", "已加载会话文件: " + f.name);
      } else {
        loadedBundleData = prevBundleData;
        loadedBundleName = prevBundleName;
        currentSourceId = prevCurSrc;
        currentSourceName = prevCurSrcName;
        desiredSourceId = prevDesiredSrc;
        initializedSelection = prevInitSel;
        initializedExtSelection = prevInitExt;
        if (prevSrcSelVal) setSelectValueIfPresent("sourceBrowser", prevSrcSelVal);
        const cbEl = document.getElementById("clearBundleBtn");
        if (cbEl) cbEl.hidden = prevClearHide;
      }
    } catch (err) {
      showNotice("error", "读取会话文件失败: " + err.message);
    } finally {
      setBusy(false, "none");
      e.target.value = "";
    }
  };
  reader.readAsArrayBuffer(f);
});
function base64ToUint8Array(b64) {
  const clean = String(b64 || "").replace(/[\r\n\s]/g, "");
  if (typeof atob === "function") {
    const bin = atob(clean);
    const out = new Uint8Array(bin.length);
    for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i) & 0xff;
    return out;
  }
  const alpha = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  const lut = Object.create(null);
  for (let i = 0; i < alpha.length; i++) lut[alpha.charAt(i)] = i;
  const pad = clean.endsWith("==") ? 2 : (clean.endsWith("=") ? 1 : 0);
  const byteLen = Math.max(0, Math.floor((clean.length * 3) / 4) - pad);
  const out = new Uint8Array(byteLen);
  let p = 0;
  for (let i = 0; i < clean.length; i += 4) {
    const c0 = lut[clean.charAt(i)] || 0;
    const c1 = lut[clean.charAt(i + 1)] || 0;
    const c2 = lut[clean.charAt(i + 2)] || 0;
    const c3 = lut[clean.charAt(i + 3)] || 0;
    const n = (c0 << 18) | (c1 << 12) | (c2 << 6) | c3;
    if (p < byteLen) out[p++] = (n >> 16) & 0xff;
    if (p < byteLen) out[p++] = (n >> 8) & 0xff;
    if (p < byteLen) out[p++] = n & 0xff;
  }
  return out;
}

document.getElementById("btnExport").addEventListener("click", async function(e) {
  if (busy || catalogLoading) return;
  const profs = getCheckedProfiles();
  const hideTrkExp = document.getElementById("hideTrackers").checked;
  const chosen = allSites.filter(function(s) {
    if (hideTrkExp && s.is_tracker_domain) return false;
    return selectedDomains.has(s.base_domain) && usableCountsForSite(s).total > 0;
  }).map(function(s) { return s.base_domain; });
  const incExtFlag = document.getElementById("includeExtensions").checked;
  const chosenExts = incExtFlag
    ? allExtensions.filter(function(e) { return e.can_migrate && selectedExtIds.has(e.ext_key); }).map(function(e) { return e.ext_key; })
    : [];
  if (!chosen.length && !chosenExts.length) {
    showNotice("warn", "请先勾选要导出的站点或拓展。");
    return;
  }
  let exportPassphrase = null;
  if (e && e.shiftKey) {
    const pw = window.prompt("导出加密会话包 (.psb · 210,000 轮 PBKDF2-SHA256)：请输入保护口令（留空则导出明文 .json）：", "");
    if (pw === null) return;
    if (pw.length > 0) exportPassphrase = pw;
  }
  setBusy(true, "export");
  showNotice("warn", exportPassphrase
    ? "正在读取并使用 PBKDF2-SHA256 加密打包所选会话与拓展配置…"
    : "正在读取并打包所选会话与拓展配置数据…");
  try {
    const exportPayload = {
      source_browser: loadedBundleData ? null : (currentSourceId || null),
      bundle_data: loadedBundleData,
      arc_profiles: profs,
      selected_base_domains: chosen,
      include_cookies: chosen.length > 0,
      include_session: document.getElementById("includeSession").checked,
      include_local_storage: chosen.length > 0 && document.getElementById("includeLocalStorage").checked,
      include_extensions: chosenExts.length > 0,
      selected_extension_ids: chosenExts,
      strip_waf_cookies: document.getElementById("stripWafCookies").checked,
      auto_link_sso: document.getElementById("autoLinkSso").checked
    };
    if (exportPassphrase) exportPayload.passphrase = exportPassphrase;
    const res = await api("/api/export", exportPayload);
    const isPsb = Boolean(res && res.encrypted && res.psb_b64);
    const blob = isPsb
      ? new Blob([base64ToUint8Array(res.psb_b64)], { type: "application/octet-stream" })
      : new Blob([JSON.stringify(res.bundle, null, 2)], { type: "application/json" });
    const a = document.createElement("a");
    a.href = URL.createObjectURL(blob);
    a.download = res.filename || (isPsb ? "browser-sessions-export.psb" : "browser-sessions-export.json");
    document.body.appendChild(a);
    a.click();
    a.remove();
    setTimeout(function() { URL.revokeObjectURL(a.href); }, 1500);
    const expDesc = (chosen.length && chosenExts.length)
      ? (chosen.length + " 个站点与 " + chosenExts.length + " 个拓展/配置")
      : (chosenExts.length ? (chosenExts.length + " 个拓展及配置") : (chosen.length + " 个站点"));
    showNotice("ok", "已导出 " + expDesc + " 的" + (isPsb ? "加密会话包" : "便携包") + " (" + (res.filename || (isPsb ? "psb" : "json")) + ")。");
  } catch (err) {
    showNotice("error", err.message);
  } finally {
    setBusy(false, "none");
  }
});


const jobChannel = (typeof BroadcastChannel !== "undefined") ? new BroadcastChannel("browser_sessions_job_v1") : null;
if (jobChannel) {
  jobChannel.onmessage = function(ev) {
    const d = ev && ev.data;
    if (d && d.type === "job_claimed" && !window.__bsHasUrlJob) {
      try {
        if (!d.job_id || sessionStorage.getItem("bs_pending_job_id") === d.job_id) {
          sessionStorage.removeItem("bs_pending_job_id");
        }
      } catch (e) {}
    }
  };
}

function detectPendingBootJobId() {
  try {
    const params = new URLSearchParams(window.location.search || "");
    const urlJob = params.get("job");
    if (urlJob) {
      window.__bsHasUrlJob = true;
      try {
        params.delete("job");
        const qLeft = params.toString();
        const cleanUrl = window.location.pathname + (qLeft ? ("?" + qLeft) : "") + window.location.hash;
        window.history.replaceState(null, "", cleanUrl || "/");
      } catch (e) {}
      if (jobChannel) {
        try { jobChannel.postMessage({ type: "job_claimed", job_id: urlJob }); } catch (e) {}
      }
      return urlJob;
    }
  } catch (e) {}
  try {
    const ssJob = sessionStorage.getItem("bs_pending_job_id");
    if (ssJob) return ssJob;
  } catch (e) {}
  try {
    const rawLast = localStorage.getItem("bs_last_pending_job");
    const consumed = localStorage.getItem("bs_consumed_job_id") || "";
    if (rawLast) {
      const parsed = JSON.parse(rawLast);
      if (parsed && parsed.id && parsed.id !== consumed && (Date.now() - (parsed.ts || 0)) < 90000) {
        return parsed.id;
      }
    }
  } catch (e) {}
  return "";
}

async function bootWorkbench() {
  applyInitialSavedSelectPlaceholders();
  applyInitialSavedWorkbenchPrefs();
  const jobId = detectPendingBootJobId();
  if (!jobId) {
    const saved = readSavedBrowserRoute();
    const bootRouteDesc = (saved.source || saved.target)
      ? ((saved.source_name || saved.source || "自动检测") + " → " + (saved.target_name || saved.target || "自动检测"))
      : "";
    await refreshAll(undefined, undefined, undefined, {
      reason: bootRouteDesc
        ? ("正在恢复上次选择的浏览器路线 (" + bootRouteDesc + ") 并扫描会话目录…")
        : "正在扫描本机浏览器与会话目录…",
      badgeText: "正在扫描…"
    });
    return;
  }
  setBusy(true, "none");
  try {
    for (let attempt = 0; attempt < 60; attempt++) {
      let st = null;
      try {
        st = await api("/api/job_status", { job_id: jobId });
      } catch (e) {
        if (e && e.code === "csrf_expired") {
          clearPendingSelfJob(jobId);
          showNotice("error", e.message || "本地工作台服务已热更新，请刷新当前页面。");
          return;
        }
        await new Promise(function(r) { setTimeout(r, 350); });
        continue;
      }
      if (!st || st.status === "not_found") {
        clearPendingSelfJob(jobId);
        await refreshAll();
        return;
      }
      if (st.status === "running") {
        showNotice("warn", "正在等待后台写入任务收尾…");
        await new Promise(function(r) { setTimeout(r, 350); });
        continue;
      }
      clearPendingSelfJob(jobId);
      if (st.status === "error") {
        await refreshAll(st.target_profile || null, st.source_browser || undefined, st.target_browser || undefined, { keepNotice: true });
        showNotice("error", st.error || "迁移或回滚执行失败。");
        return;
      }
      await refreshAll(st.target_profile || null, st.source_browser || undefined, st.target_browser || undefined, {
        reason: "后台任务已完成，正在同步最新目录状态…",
        badgeText: "正在同步结果…",
        keepNotice: true
      });
      if (st.kind === "import" && st.report) {
        const tName = st.target_name || currentTargetName;
        const rNote = st.report.target_relaunched ? ("，已自动重启 " + tName) : "";
        const eCnt = st.ext_count || ((st.report.extension_results || []).length);
        const sCnt = st.site_count || 0;
        const scopeDesc = (sCnt > 0 && eCnt > 0) ? (sCnt + " 个站点与 " + eCnt + " 个拓展/配置") : (eCnt > 0 ? (eCnt + " 个拓展及配置") : (sCnt + " 个站点会话"));
        showNotice("ok", "迁移完成：所选 " + scopeDesc + " 已写入并通过完整性自检" + rNote + "。");
        renderReportPanel(st.report, sCnt, eCnt);
      } else if (st.kind === "rollback") {
        const tName = st.target_name || currentTargetName;
        const rbNote = st.target_relaunched ? ("（已自动重启 " + tName + "）") : "";
        showNotice("ok", "已无损恢复至最近备份: " + (st.restored_from || "") + rbNote);
      }
      return;
    }
    clearPendingSelfJob(jobId);
    await refreshAll();
  } finally {
    setBusy(false, "none");
  }
}

bootWorkbench();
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
    rendered_html = GUI_TEMPLATE.replace("__CSRF_TOKEN__", json.dumps(csrf_token)).replace("__TOOL_VERSION__", TOOL_VERSION)
    jobs_lock = threading.Lock()
    mutation_lock = threading.Lock()
    completed_jobs: Dict[str, Dict[str, Any]] = {}
    latest_ext_guide_path: List[Optional[str]] = [None]

    class Handler(http.server.BaseHTTPRequestHandler):
        def log_message(self, fmt: str, *args: Any) -> None:
            return

        def _send_json(self, status: int, payload: Dict[str, Any]) -> None:
            body = _json_dumps_utf8_safe(payload).encode("utf-8")
            try:
                self.send_response(status)
                self.send_header("Content-Type", "application/json; charset=utf-8")
                self.send_header("Cache-Control", "no-store")
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)
            except (BrokenPipeError, ConnectionResetError):
                return

        def _resolve_viewer_browser_id(self, installed_ids: Set[str]) -> Optional[str]:
            if not installed_ids:
                return None
            cached_on_conn = getattr(self.connection, "_c2f_viewer_bid", None)
            if isinstance(cached_on_conn, str) and cached_on_conn in installed_ids:
                return cached_on_conn
            srv_port = int(self.server.server_address[1]) if self.server and self.server.server_address else 0
            det = _detect_http_request_browser_id(
                self.client_address,
                self.headers,
                installed_ids,
                server_port=srv_port,
            )
            if det:
                try:
                    setattr(self.connection, "_c2f_viewer_bid", det)
                except Exception:
                    pass
            return det

        def _check_loopback_security(self, *, is_post: bool) -> bool:
            srv_p = int(self.server.server_address[1])
            allowed_hosts = {
                f"127.0.0.1:{srv_p}",
                f"localhost:{srv_p}",
                f"[::1]:{srv_p}",
                "127.0.0.1",
                "localhost",
                "[::1]",
            }
            raw_host = (self.headers.get("Host") or "").strip().lower()
            if not raw_host or raw_host not in allowed_hosts:
                self._send_json(403, {"error": "拒绝非本地回环 Host 请求 (DNS Rebinding 防护)。", "code": "dns_rebinding_blocked"})
                return False
            if is_post:
                raw_origin = (self.headers.get("Origin") or "").strip().lower()
                allowed_origins = {
                    f"http://127.0.0.1:{srv_p}",
                    f"http://localhost:{srv_p}",
                    f"http://[::1]:{srv_p}",
                }
                if raw_origin and raw_origin not in allowed_origins:
                    self._send_json(403, {"error": "拒绝跨源 Origin 请求。", "code": "cross_origin_blocked"})
                    return False
                sfs = (self.headers.get("Sec-Fetch-Site") or "").strip().lower()
                if sfs and sfs not in ("same-origin", "none"):
                    self._send_json(403, {"error": "拒绝跨站 Sec-Fetch-Site 请求。", "code": "cross_site_blocked"})
                    return False
            return True

        def do_GET(self) -> None:
            if not self._check_loopback_security(is_post=False):
                return
            req_path = urllib.parse.urlsplit(self.path).path
            if req_path == "/api/health":
                self._send_json(200, {"ok": True, "app": "browser-sessions", "version": TOOL_VERSION, "pid": os.getpid()})
                return
            if req_path == "/extensions-guide":
                with jobs_lock:
                    gp = latest_ext_guide_path[0]
                if gp and Path(gp).is_file():
                    gbody = Path(gp).read_bytes()
                    try:
                        self.send_response(200)
                        self.send_header("Content-Type", "text/html; charset=utf-8")
                        self.send_header("Cache-Control", "no-store")
                        self.send_header("Content-Length", str(len(gbody)))
                        self.end_headers()
                        self.wfile.write(gbody)
                    except (BrokenPipeError, ConnectionResetError):
                        pass
                    return
                expired_html = (
                    "<!doctype html><html lang=\"zh-CN\"><head><meta charset=\"utf-8\">"
                    "<title>拓展安装向导未生成或已过期</title>"
                    "<style>body{font-family:-apple-system,BlinkMacSystemFont,sans-serif;padding:40px;color:#1f2328;background:#f6f8fa;}"
                    ".card{max-width:520px;margin:0 auto;background:#fff;border:1px solid #d0d7de;border-radius:10px;padding:24px;}"
                    "h1{font-size:16px;margin:0 0 10px;}p{font-size:13px;line-height:1.6;color:#57606a;margin:0;}</style></head>"
                    "<body><div class=\"card\"><h1>当前暂无待处理的拓展安装向导</h1>"
                    "<p>最近一次迁移未产生需要手动确认安装的拓展，或临时向导文件已清理。请返回 browser-sessions 工作台重新执行拓展迁移。</p>"
                    "</div></body></html>"
                ).encode("utf-8")
                try:
                    self.send_response(404)
                    self.send_header("Content-Type", "text/html; charset=utf-8")
                    self.send_header("Cache-Control", "no-store")
                    self.send_header("Content-Length", str(len(expired_html)))
                    self.end_headers()
                    self.wfile.write(expired_html)
                except (BrokenPipeError, ConnectionResetError):
                    pass
                return
            if req_path != "/":
                self.send_error(404)
                return
            body = rendered_html.encode("utf-8")
            try:
                self.send_response(200)
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.send_header("Cache-Control", "no-store")
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)
            except (BrokenPipeError, ConnectionResetError):
                return

        def do_POST(self) -> None:
            if not self._check_loopback_security(is_post=True):
                return
            tok_hdr = str(self.headers.get("X-C2F-Token") or self.headers.get("X-Arc2Zen-Token") or "")
            if not hmac.compare_digest(tok_hdr, csrf_token):
                self._send_json(403, {"error": "Invalid CSRF token", "code": "csrf_expired"})
                return
            if self.headers.get("Transfer-Encoding"):
                self._send_json(400, {"error": "不支持分块传输编码 (Transfer-Encoding)。", "code": "unsupported_transfer_encoding"})
                return
            try:
                try:
                    length = int(self.headers.get("Content-Length") or 0)
                    if length < 0:
                        raise ValueError("Negative Content-Length")
                    if length > 256 * 1024 * 1024:
                        self._send_json(413, {"error": "请求体超过 256 MiB 安全上限。", "code": "payload_too_large"})
                        return
                    req = json.loads(self.rfile.read(length).decode("utf-8")) if length > 0 else {}
                except (ValueError, UnicodeDecodeError, RecursionError) as parse_exc:
                    self._send_json(400, {"error": f"无效的 JSON 请求体: {parse_exc}", "code": "bad_json"})
                    return
                if not isinstance(req, dict):
                    self._send_json(400, {"error": "请求体必须为 JSON 对象。", "code": "bad_json"})
                    return

                def _opt_str_list(val: Any, field: str) -> Optional[List[str]]:
                    if val is None:
                        return None
                    if not isinstance(val, list) or not all(isinstance(x, str) for x in val):
                        raise MigrationError(f"参数 `{field}` 必须为字符串数组。", "invalid_args")
                    return val

                req_arc_profs = _opt_str_list(req.get("arc_profiles"), "arc_profiles") or ()
                req_domains = _opt_str_list(req.get("domains"), "domains") or ()
                req_sel_bds = _opt_str_list(req.get("selected_base_domains"), "selected_base_domains")
                req_sel_exts = _opt_str_list(req.get("selected_extension_ids"), "selected_extension_ids")
                raw_zp_in = req.get("zen_profile")
                if raw_zp_in is not None and not isinstance(raw_zp_in, str):
                    raise MigrationError("参数 `zen_profile` 必须为字符串。", "invalid_args")

                raw_bundle_in = req.get("bundle_data")
                bundle_in = _decode_bundle_obj(raw_bundle_in) if raw_bundle_in else None
                if bundle_in is not None:
                    if not isinstance(bundle_in, dict) or not isinstance(bundle_in.get("profiles", []), list):
                        raise MigrationError("无效的会话包结构 (`profiles` 必须为数组)。", "bundle_invalid")
                    for bp_chk in bundle_in.get("profiles", []):
                        if not isinstance(bp_chk, dict):
                            raise MigrationError("无效的会话包配置项。", "bundle_invalid")
                        if bp_chk.get("cookies") is not None and not isinstance(bp_chk.get("cookies"), list):
                            raise MigrationError("无效的会话包 `cookies` 字段。", "bundle_invalid")
                        if bp_chk.get("local_storage") is not None and not isinstance(bp_chk.get("local_storage"), dict):
                            raise MigrationError("无效的会话包 `local_storage` 字段。", "bundle_invalid")
                raw_req_src = req.get("source_browser")
                raw_req_tgt = req.get("target_browser")
                req_path = urllib.parse.urlsplit(self.path).path
                if req_path == "/api/scan":
                    clear_runtime_caches(running_only=not bool(req.get("force_refresh")))
                eff_source = arc_path if (req_path == "/api/scan" and arc_path) else (raw_req_src or arc_path)
                eff_target = zen_path if (req_path == "/api/scan" and zen_path) else (raw_req_tgt or zen_path)
                all_choices_cached = discover_all_browser_endpoints()
                installed_ids = {c["id"] for c in all_choices_cached}
                viewer_bid = self._resolve_viewer_browser_id(installed_ids)

                if req_path == "/api/scan":
                    if eff_source and not arc_path and not bundle_in:
                        try:
                            resolve_any_endpoint(eff_source, for_source=True, include_storage_counts=False)
                        except MigrationError as src_exc:
                            if src_exc.code in ("browser_not_found", "arc_not_found", "zen_not_found"):
                                eff_source = None
                                raw_req_src = None
                            else:
                                raise
                    if eff_target and not zen_path:
                        try:
                            resolve_any_endpoint(eff_target, include_storage_counts=False)
                        except MigrationError as tgt_exc:
                            if tgt_exc.code in ("browser_not_found", "arc_not_found", "zen_not_found"):
                                eff_target = None
                                raw_req_tgt = None
                            else:
                                raise

                if not eff_target and viewer_bid:
                    norm_src = _normalize_browser_id_alias(str(eff_source)) if eff_source else ""
                    if not norm_src or norm_src != viewer_bid or len(all_choices_cached) <= 1:
                        eff_target = viewer_bid

                def _resolve_gui_endpoints() -> Tuple[Optional[ResolvedEndpoint], ResolvedEndpoint]:
                    multi = len(all_choices_cached) > 1
                    if bundle_in:
                        t_only = resolve_any_endpoint(eff_target, prefer_engine=("gecko" if not eff_target else None), include_storage_counts=False)
                        return None, t_only
                    if eff_target and not eff_source:
                        t_res = resolve_any_endpoint(eff_target, include_storage_counts=False)
                        s_res = resolve_any_endpoint(None, exclude_id=(t_res.browser_id if multi else None), for_source=True)
                        return s_res, t_res
                    if eff_source and not eff_target:
                        s_res = resolve_any_endpoint(eff_source, for_source=True)
                        t_res = resolve_any_endpoint(
                            None,
                            prefer_engine=("gecko" if s_res.engine == "chromium" else None),
                            exclude_id=(s_res.browser_id if multi else None),
                            include_storage_counts=False,
                        )
                        return s_res, t_res
                    if eff_source and eff_target:
                        s_res = resolve_any_endpoint(eff_source, for_source=True)
                        t_res = resolve_any_endpoint(eff_target, include_storage_counts=False)
                        if s_res.browser_id == t_res.browser_id and not arc_path and not zen_path and multi:
                            if raw_req_tgt or (not raw_req_src and eff_target == viewer_bid):
                                s_res = resolve_any_endpoint(None, exclude_id=t_res.browser_id, for_source=True)
                            else:
                                t_res = resolve_any_endpoint(None, exclude_id=s_res.browser_id, include_storage_counts=False)
                        return s_res, t_res
                    s_res = resolve_any_endpoint(None, for_source=True)
                    t_res = resolve_any_endpoint(
                        None,
                        prefer_engine=("gecko" if s_res.engine == "chromium" else None),
                        exclude_id=(s_res.browser_id if multi else None),
                        include_storage_counts=False,
                    )
                    return s_res, t_res

                def _safe_gui_zen_profile_arg(ep_obj: Optional[ResolvedEndpoint], raw_prof_sel: Any) -> Optional[str]:
                    sel_s = str(raw_prof_sel).strip() if raw_prof_sel else ""
                    if not sel_s:
                        return None
                    if ep_obj is not None and ep_obj.engine == "gecko":
                        try:
                            select_zen_profile(ep_obj.gecko_profiles, sel_s)
                        except MigrationError as zp_err:
                            if zp_err.code == "zen_profile_not_found":
                                return None
                            raise
                    elif ep_obj is not None and ep_obj.engine == "chromium":
                        try:
                            select_chromium_profile(ep_obj.chromium_profiles, sel_s)
                        except MigrationError as cp_err:
                            if cp_err.code == "chromium_profile_not_found":
                                return None
                            raise
                    return sel_s

                def _evict_completed_job_locked() -> None:
                    if len(completed_jobs) < 16:
                        return
                    victim = next((k for k, v in completed_jobs.items() if v.get("status") != "running"), None)
                    if victim is not None:
                        completed_jobs.pop(victim, None)

                if req_path == "/api/job_status":
                    jid = str(req.get("job_id") or "")
                    with jobs_lock:
                        j_entry = dict(completed_jobs[jid]) if jid in completed_jobs else None
                    if j_entry is None:
                        self._send_json(200, {"status": "not_found"})
                    else:
                        self._send_json(200, j_entry)
                elif req_path == "/api/scan":
                    src_ep, tgt_ep = _resolve_gui_endpoints()
                    all_choices = all_choices_cached
                    src_choices_ranked = discover_all_browser_endpoints(for_source=True)
                    src_choices = (
                        [{"id": src_ep.browser_id, "name": src_ep.display_name, "engine": src_ep.engine, "root": str(src_ep.root_path)}]
                        if (arc_path and src_ep)
                        else (src_choices_ranked or ([{"id": src_ep.browser_id, "name": src_ep.display_name, "engine": src_ep.engine, "root": str(src_ep.root_path)}] if src_ep else []))
                    )
                    tgt_choices = (
                        [{"id": tgt_ep.browser_id, "name": tgt_ep.display_name, "engine": tgt_ep.engine, "root": str(tgt_ep.root_path)}]
                        if zen_path
                        else (all_choices or [{"id": tgt_ep.browser_id, "name": tgt_ep.display_name, "engine": tgt_ep.engine, "root": str(tgt_ep.root_path)}])
                    )

                    sel_zp: Optional[ZenProfile] = None
                    if tgt_ep.engine == "gecko":
                        try:
                            sel_zp = select_zen_profile(tgt_ep.gecko_profiles, req.get("zen_profile"))
                        except MigrationError as zp_exc:
                            if zp_exc.code == "zen_profile_not_found" and req.get("zen_profile"):
                                sel_zp = select_zen_profile(tgt_ep.gecko_profiles, None)
                            else:
                                raise
                        sel_tgt_path = str(sel_zp.path)
                        tgt_running = is_zen_running(sel_zp.path)
                        single_g = len(tgt_ep.gecko_profiles) == 1
                        tgt_prof_list = [
                            {
                                "name": zp.name,
                                "path": str(zp.path),
                                "schema_version": zp.schema_version,
                                "running": (_is_gecko_profile_locked(zp.path) or (tgt_running and single_g)),
                            }
                            for zp in tgt_ep.gecko_profiles
                        ]
                    else:
                        try:
                            sel_cp = select_chromium_profile(tgt_ep.chromium_profiles, req.get("zen_profile"))
                        except MigrationError as cp_exc:
                            if cp_exc.code == "chromium_profile_not_found" and req.get("zen_profile"):
                                sel_cp = select_chromium_profile(tgt_ep.chromium_profiles, None)
                            else:
                                raise
                        sel_tgt_path = str(sel_cp.profile_dir)
                        tgt_running = is_chromium_running(tgt_ep.root_path, tgt_ep.chromium_spec)
                        tgt_prof_list = [
                            {
                                "name": f"{cp.display_name} ({cp.dir_name})",
                                "path": str(cp.profile_dir),
                                "schema_version": 24,
                                "running": (tgt_running and cp.profile_dir == sel_cp.profile_dir),
                            }
                            for cp in tgt_ep.chromium_profiles
                        ]

                    rows = []
                    if bundle_in:
                        for bp in bundle_in.get("profiles", []):
                            pid = str(bp.get("id") or "Default")
                            rows.append({
                                "dir_name": pid, "display_name": str(bp.get("label") or pid),
                                "spaces": bp.get("spaces") or [], "total_rows": len(bp.get("cookies") or []),
                                "encrypted_rows": 0,
                                "ls_origins_count": len(
                                    set((bp.get("local_storage") or {}).keys())
                                    | {
                                        str(ou_c)
                                        for ck_s, cm_d in ((bp.get("local_storage_by_container") or {}).items() if isinstance(bp.get("local_storage_by_container"), dict) else ())
                                        if str(ck_s).isdigit() and int(ck_s) < 0x7FFFFFFF and isinstance(cm_d, dict)
                                        for ou_c in cm_d
                                    }
                                ),
                                "ls_keys_count": len(
                                    {(str(ou_b), str(kn_b)) for ou_b, kv_b in (bp.get("local_storage") or {}).items() if isinstance(kv_b, dict) for kn_b in kv_b}
                                    | {
                                        (str(ou_c), str(kn_c))
                                        for ck_s, cm_d in ((bp.get("local_storage_by_container") or {}).items() if isinstance(bp.get("local_storage_by_container"), dict) else ())
                                        if str(ck_s).isdigit() and int(ck_s) < 0x7FFFFFFF and isinstance(cm_d, dict)
                                        for ou_c, kv_c in cm_d.items() if isinstance(kv_c, dict)
                                        for kn_c in kv_c
                                    }
                                ),
                                "user_context_id": 0, "container_name": tgt_ep.display_name,
                                "match_reason": "从便携会话文件导入", "needs_creation": False,
                            })
                    elif src_ep and src_ep.engine == "chromium":
                        if tgt_ep.engine == "gecko" and sel_zp is not None:
                            m_by = {m.arc_dir_name: m for m in build_profile_mappings(src_ep.chromium_profiles, sel_zp)}
                        else:
                            m_by = {}
                        for ap in src_ep.chromium_profiles:
                            m = m_by.get(ap.dir_name)
                            rows.append({
                                "dir_name": ap.dir_name, "display_name": ap.display_name, "spaces": ap.space_names,
                                "total_rows": ap.total_rows, "encrypted_rows": ap.encrypted_rows,
                                "ls_origins_count": ap.ls_origins_count, "ls_keys_count": ap.ls_keys_count,
                                "user_context_id": m.user_context_id if m else 0,
                                "container_name": m.container_name if m else Path(sel_tgt_path).name,
                                "match_reason": m.match_reason if m else f"同内核重编码写入 {tgt_ep.display_name}",
                                "needs_creation": m.needs_container_creation if m else False,
                            })
                    elif src_ep and src_ep.engine == "gecko":
                        scan_now_us = int(time.time() * 1_000_000)
                        for gp in src_ep.gecko_profiles:
                            ls_c, _ = read_gecko_profile_local_storage(gp.path)
                            ls_orig_cnt = sum(len(om) for om in ls_c.values())
                            ls_key_cnt = sum(len(kv) for om in ls_c.values() for kv in om.values())
                            if gp.cookies_db_path.is_file():
                                g_cks_scan, _ = read_and_convert_gecko_profile_cookies(
                                    gp,
                                    now_us=scan_now_us,
                                    include_session=True,
                                    strip_waf_cookies=False,
                                )
                                ck_cnt = len(g_cks_scan)
                            else:
                                ck_cnt = 0
                            rows.append({
                                "dir_name": gp.name, "display_name": gp.name,
                                "spaces": [w.name for w in gp.workspaces if w.name],
                                "total_rows": ck_cnt, "encrypted_rows": 0,
                                "ls_origins_count": ls_orig_cnt, "ls_keys_count": ls_key_cnt,
                                "user_context_id": 0, "container_name": Path(sel_tgt_path).name,
                                "match_reason": f"迁移至 {tgt_ep.display_name}", "needs_creation": False,
                            })

                    self._send_json(
                        200,
                        {
                            "version": TOOL_VERSION,
                            "viewer_browser_id": viewer_bid or "",
                            "arc_root": str(src_ep.root_path) if src_ep else "bundle",
                            "source_browsers": src_choices,
                            "selected_source_id": "__bundle__" if bundle_in else (src_ep.browser_id if src_ep else ""),
                            "selected_source_name": "会话文件" if bundle_in else (src_ep.display_name if src_ep else ""),
                            "target_browsers": tgt_choices,
                            "selected_target_id": tgt_ep.browser_id,
                            "selected_target_name": tgt_ep.display_name,
                            "selected_zen_path": sel_tgt_path,
                            "zen_running": tgt_running,
                            "zen_profiles": tgt_prof_list,
                            "rows": rows,
                        },
                    )
                elif req_path == "/api/sites":
                    src_ep, tgt_ep = _resolve_gui_endpoints()
                    eff_zp_arg = _safe_gui_zen_profile_arg(tgt_ep, req.get("zen_profile"))
                    catalog = scan_any_site_catalog(
                        src_ep,
                        source_profile_filters=req_arc_profs,
                        target_ep=tgt_ep,
                        target_profile_selector=eff_zp_arg,
                        bundle_data=bundle_in,
                    )
                    self._send_json(200, {"sites": [dataclasses.asdict(s) for s in catalog]})
                elif req_path == "/api/extensions":
                    src_ep, tgt_ep = _resolve_gui_endpoints()
                    eff_zp_arg = _safe_gui_zen_profile_arg(tgt_ep, req.get("zen_profile"))
                    ext_cat = scan_any_extension_catalog(
                        src_ep,
                        source_profile_filters=req_arc_profs,
                        target_ep=tgt_ep,
                        target_profile_selector=eff_zp_arg,
                        bundle_data=bundle_in,
                    )
                    self._send_json(200, {"extensions": [dataclasses.asdict(e) for e in ext_cat]})
                elif req_path == "/api/export":
                    exp_inc_ck = True if req.get("include_cookies") is None else bool(req.get("include_cookies"))
                    if bundle_in:
                        b_dict = filter_bundle_dict_for_export(
                            bundle_in,
                            source_profile_filters=req_arc_profs,
                            selected_base_domains=req_sel_bds,
                            include_cookies=exp_inc_ck,
                            include_session=bool(req.get("include_session", True)),
                            include_local_storage=bool(req.get("include_local_storage", True)),
                            include_extensions=bool(req.get("include_extensions", False)),
                            selected_extension_ids=req_sel_exts,
                            strip_waf_cookies=bool(req.get("strip_waf_cookies", True)),
                            auto_link_sso=bool(req.get("auto_link_sso", True)),
                        )
                    else:
                        exp_src_ep, _ = _resolve_gui_endpoints()
                        exp_src_sel = eff_source or (exp_src_ep.browser_id if exp_src_ep else None)
                        b_dict = export_sessions_to_bundle_dict(
                            source_selector=exp_src_sel,
                            source_profile_filters=req_arc_profs,
                            selected_base_domains=req_sel_bds,
                            include_cookies=exp_inc_ck,
                            include_session=bool(req.get("include_session", True)),
                            include_local_storage=bool(req.get("include_local_storage", True)),
                            include_extensions=bool(req.get("include_extensions", False)),
                            selected_extension_ids=req_sel_exts,
                            strip_waf_cookies=bool(req.get("strip_waf_cookies", True)),
                            auto_link_sso=bool(req.get("auto_link_sso", True)),
                        )
                    bname = str((b_dict.get("source") or {}).get("browser_id") or "browser").replace("/", "-")
                    stamp = dt.datetime.now().strftime("%Y%m%d-%H%M%S")
                    exp_pw = req.get("passphrase")
                    if exp_pw is not None and not isinstance(exp_pw, str):
                        raise MigrationError("参数 `passphrase` 必须为字符串。", "invalid_args")
                    if isinstance(exp_pw, str) and len(exp_pw) > 0:
                        psb_bytes = serialize_session_bundle_bytes(b_dict, passphrase=exp_pw)
                        self._send_json(
                            200,
                            {
                                "encrypted": True,
                                "psb_b64": base64.b64encode(psb_bytes).decode("ascii"),
                                "filename": f"sessions-{bname}-{stamp}.psb",
                            },
                        )
                    else:
                        safe_b = _encode_bundle_obj(b_dict)
                        self._send_json(200, {"bundle": safe_b, "filename": f"sessions-{bname}-{stamp}.json"})
                elif req_path == "/api/decode_bundle":
                    raw_b64_in = req.get("raw_b64")
                    if raw_b64_in is not None and not isinstance(raw_b64_in, str):
                        raise MigrationError("参数 raw_b64 必须为字符串。", "invalid_args")
                    raw_b64 = re.sub(r"\s+", "", raw_b64_in or "")
                    if not raw_b64:
                        raise MigrationError("缺少会话包文件数据。", "bundle_invalid")
                    pw_arg = req.get("passphrase")
                    if pw_arg is not None and not isinstance(pw_arg, str):
                        raise MigrationError("参数 passphrase 必须为字符串或 null。", "invalid_args")
                    try:
                        raw_bytes = base64.b64decode(raw_b64, validate=True)
                    except Exception:
                        raise MigrationError("会话包 Base64 数据格式无效或已损坏。", "bundle_invalid")
                    decoded_b = deserialize_session_bundle_bytes(
                        raw_bytes,
                        passphrase=pw_arg,
                    )
                    self._send_json(200, {"bundle": _encode_bundle_obj(decoded_b)})
                elif req_path == "/api/import":
                    sel_bds = req_sel_bds
                    sel_exts = req_sel_exts
                    inc_ck = req.get("include_cookies")
                    inc_ls = req.get("include_local_storage")
                    inc_ext = bool(req.get("include_extensions"))
                    inst_miss_ext = bool(req.get("install_missing_extensions", True))
                    st_waf = req.get("strip_waf_cookies")
                    lnk_sso = req.get("auto_link_sso")
                    relaunch_flag = req.get("relaunch_target")
                    cp_arg = req.get("conflict_policy") or "overwrite"
                    if cp_arg not in ("overwrite", "newer", "skip"):
                        raise MigrationError(f"无效的 conflict_policy: {cp_arg!r}", "invalid_args")
                    pm_arg = req.get("partitioned_mode") or "convert"
                    if pm_arg not in ("convert", "skip"):
                        raise MigrationError(f"无效的 partitioned_mode: {pm_arg!r}", "invalid_args")
                    is_dry = bool(req.get("dry_run"))
                    if not is_dry and not mutation_lock.acquire(blocking=False):
                        self._send_json(409, {"error": "已有迁移或回滚任务正在执行，请等待完成后重试。", "code": "busy"})
                        return
                    imp_lock_handed = False
                    try:
                        do_quit = bool(req.get("quit_zen"))
                        do_relaunch = True if relaunch_flag is None else bool(relaunch_flag)
                        src_ep_pre, tgt_ep_pre = _resolve_gui_endpoints()
                        eff_zp_imp = _safe_gui_zen_profile_arg(tgt_ep_pre, req.get("zen_profile"))
                        resolved_src_sel = None if bundle_in else (eff_source or (src_ep_pre.browser_id if src_ep_pre else None))
                        resolved_tgt_sel = eff_target or tgt_ep_pre.browser_id

                        if not is_dry and do_quit and do_relaunch and viewer_bid and tgt_ep_pre.browser_id == viewer_bid:
                            job_id = secrets.token_urlsafe(12)
                            srv_port = int(self.server.server_address[1])
                            reopen_url = f"http://127.0.0.1:{srv_port}/?job={job_id}"
                            site_cnt = len(sel_bds) if isinstance(sel_bds, list) else 0
                            ext_cnt = len(sel_exts) if (inc_ext and isinstance(sel_exts, list)) else 0
                            with jobs_lock:
                                _evict_completed_job_locked()
                                completed_jobs[job_id] = {
                                    "status": "running",
                                    "kind": "import",
                                    "target_name": tgt_ep_pre.display_name,
                                    "source_browser": resolved_src_sel,
                                    "target_browser": tgt_ep_pre.browser_id,
                                    "target_profile": eff_zp_imp,
                                    "site_count": site_cnt,
                                    "ext_count": ext_cnt,
                                }

                            def _bg_import() -> None:
                                time.sleep(0.25)
                                try:
                                    r_bg = run_universal_session_migration(
                                        source_selector=resolved_src_sel,
                                        target_selector=resolved_tgt_sel,
                                        target_profile_selector=eff_zp_imp,
                                        source_profile_filters=req_arc_profs,
                                        bundle_data=bundle_in,
                                        domain_filters=req_domains,
                                        selected_base_domains=sel_bds if sel_bds is not None else None,
                                        conflict_policy=cp_arg,
                                        include_cookies=True if inc_ck is None else bool(inc_ck),
                                        include_session=bool(req.get("include_session")),
                                        include_local_storage=True if inc_ls is None else bool(inc_ls),
                                        include_extensions=inc_ext,
                                        selected_extension_ids=sel_exts if sel_exts is not None else None,
                                        install_missing_extensions=inst_miss_ext,
                                        strip_waf_cookies=True if st_waf is None else bool(st_waf),
                                        auto_link_sso=True if lnk_sso is None else bool(lnk_sso),
                                        partitioned_mode=pm_arg,
                                        dry_run=False,
                                        quit_target=True,
                                        relaunch_target=True,
                                        open_target_after=bool(req.get("open_target_after")),
                                        target_reopen_url=reopen_url,
                                    )
                                    clear_runtime_caches()
                                    with jobs_lock:
                                        latest_ext_guide_path[0] = r_bg.pending_extension_guide or None
                                    rep_dict = {
                                        "dry_run": r_bg.dry_run,
                                        "zen_schema_version": r_bg.zen_schema_version,
                                        "expiry_unit": r_bg.expiry_unit,
                                        "backup_dir": r_bg.backup_dir,
                                        "verified_target_total": r_bg.verified_target_total,
                                        "target_was_running": r_bg.target_was_running,
                                        "target_relaunched": r_bg.target_relaunched,
                                        "totals": r_bg.summary_totals(),
                                        "profile_stats": [dataclasses.asdict(s) for s in r_bg.profile_stats],
                                        "extension_results": r_bg.extension_results,
                                        "has_extension_guide": bool(r_bg.pending_extension_guide),
                                    }
                                    with jobs_lock:
                                        completed_jobs[job_id] = {
                                            "status": "done",
                                            "kind": "import",
                                            "target_name": tgt_ep_pre.display_name,
                                            "source_browser": resolved_src_sel,
                                            "target_browser": tgt_ep_pre.browser_id,
                                            "target_profile": r_bg.zen_profile or req.get("zen_profile"),
                                            "site_count": site_cnt,
                                            "ext_count": ext_cnt,
                                            "report": rep_dict,
                                        }
                                except Exception as bg_exc:
                                    with jobs_lock:
                                        completed_jobs[job_id] = {
                                            "status": "error",
                                            "kind": "import",
                                            "source_browser": resolved_src_sel,
                                            "target_browser": tgt_ep_pre.browser_id,
                                            "target_profile": req.get("zen_profile"),
                                            "error": str(bg_exc),
                                        }
                                finally:
                                    mutation_lock.release()

                            threading.Thread(target=_bg_import, daemon=True).start()
                            imp_lock_handed = True
                            self._send_json(200, {"deferred_self_relaunch": True, "job_id": job_id, "target_name": tgt_ep_pre.display_name})
                            return

                        rep = run_universal_session_migration(
                            source_selector=resolved_src_sel,
                            target_selector=resolved_tgt_sel,
                            target_profile_selector=eff_zp_imp,
                            source_profile_filters=req_arc_profs,
                            bundle_data=bundle_in,
                            domain_filters=req_domains,
                            selected_base_domains=sel_bds if sel_bds is not None else None,
                            conflict_policy=cp_arg,
                            include_cookies=True if inc_ck is None else bool(inc_ck),
                            include_session=bool(req.get("include_session")),
                            include_local_storage=True if inc_ls is None else bool(inc_ls),
                            include_extensions=inc_ext,
                            selected_extension_ids=sel_exts if sel_exts is not None else None,
                            install_missing_extensions=inst_miss_ext,
                            strip_waf_cookies=True if st_waf is None else bool(st_waf),
                            auto_link_sso=True if lnk_sso is None else bool(lnk_sso),
                            partitioned_mode=pm_arg,
                            dry_run=is_dry,
                            quit_target=do_quit,
                            relaunch_target=do_relaunch,
                            open_target_after=bool(req.get("open_target_after")),
                        )
                        if not is_dry:
                            clear_runtime_caches()
                        with jobs_lock:
                            latest_ext_guide_path[0] = rep.pending_extension_guide or None
                        self._send_json(
                            200,
                            {
                                "dry_run": rep.dry_run,
                                "zen_schema_version": rep.zen_schema_version,
                                "expiry_unit": rep.expiry_unit,
                                "backup_dir": rep.backup_dir,
                                "verified_target_total": rep.verified_target_total,
                                "target_was_running": rep.target_was_running,
                                "target_relaunched": rep.target_relaunched,
                                "totals": rep.summary_totals(),
                                "profile_stats": [dataclasses.asdict(s) for s in rep.profile_stats],
                                "extension_results": rep.extension_results,
                                "has_extension_guide": bool(rep.pending_extension_guide),
                            },
                        )
                    finally:
                        if not is_dry and not imp_lock_handed:
                            mutation_lock.release()
                elif req_path == "/api/rollback":
                    if not mutation_lock.acquire(blocking=False):
                        self._send_json(409, {"error": "已有迁移或回滚任务正在执行，请等待完成后重试。", "code": "busy"})
                        return
                    rb_lock_handed = False
                    try:
                        relaunch_flag = req.get("relaunch_target")
                        do_quit = bool(req.get("quit_zen"))
                        do_relaunch = True if relaunch_flag is None else bool(relaunch_flag)
                        tgt_ep_pre = resolve_any_endpoint(eff_target, prefer_engine=("gecko" if not eff_target else None))
                        eff_zp_rb = _safe_gui_zen_profile_arg(tgt_ep_pre, req.get("zen_profile"))

                        if do_quit and do_relaunch and viewer_bid and tgt_ep_pre.browser_id == viewer_bid:
                            job_id = secrets.token_urlsafe(12)
                            srv_port = int(self.server.server_address[1])
                            reopen_url = f"http://127.0.0.1:{srv_port}/?job={job_id}"
                            with jobs_lock:
                                _evict_completed_job_locked()
                                completed_jobs[job_id] = {
                                    "status": "running",
                                    "kind": "rollback",
                                    "target_name": tgt_ep_pre.display_name,
                                    "target_browser": tgt_ep_pre.browser_id,
                                    "target_profile": eff_zp_rb,
                                }

                            def _bg_rollback() -> None:
                                time.sleep(0.25)
                                try:
                                    rb_path, rb_rel = rollback_any_target_with_status(
                                        eff_target or tgt_ep_pre.browser_id,
                                        target_profile_selector=eff_zp_rb,
                                        quit_target=True,
                                        relaunch_target=True,
                                        target_reopen_url=reopen_url,
                                    )
                                    clear_runtime_caches()
                                    with jobs_lock:
                                        completed_jobs[job_id] = {
                                            "status": "done",
                                            "kind": "rollback",
                                            "target_name": tgt_ep_pre.display_name,
                                            "target_browser": tgt_ep_pre.browser_id,
                                            "target_profile": eff_zp_rb,
                                            "restored_from": str(rb_path),
                                            "target_relaunched": rb_rel,
                                        }
                                except Exception as bg_exc:
                                    with jobs_lock:
                                        completed_jobs[job_id] = {
                                            "status": "error",
                                            "kind": "rollback",
                                            "target_browser": tgt_ep_pre.browser_id,
                                            "target_profile": eff_zp_rb,
                                            "error": str(bg_exc),
                                        }
                                finally:
                                    mutation_lock.release()

                            threading.Thread(target=_bg_rollback, daemon=True).start()
                            rb_lock_handed = True
                            self._send_json(200, {"deferred_self_relaunch": True, "job_id": job_id, "target_name": tgt_ep_pre.display_name})
                            return

                        restored, did_relaunch = rollback_any_target_with_status(
                            eff_target,
                            target_profile_selector=eff_zp_rb,
                            quit_target=do_quit,
                            relaunch_target=do_relaunch,
                        )
                        clear_runtime_caches()
                        self._send_json(200, {"restored_from": str(restored), "target_relaunched": did_relaunch})
                    finally:
                        if not rb_lock_handed:
                            mutation_lock.release()
                elif req_path == "/api/open_target":
                    tgt_ep_open = resolve_any_endpoint(eff_target, prefer_engine=("gecko" if not eff_target else None))
                    eff_zp_open = _safe_gui_zen_profile_arg(tgt_ep_open, req.get("zen_profile"))
                    bname, ok = open_any_target_browser(
                        eff_target,
                        target_profile_selector=eff_zp_open,
                        launch_hint=None,
                    )
                    if not ok:
                        raise MigrationError(f"未能自动定位并启动 {bname} 应用程序，请手动打开浏览器。", "launch_failed")
                    self._send_json(200, {"browser_name": bname, "launched": ok})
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
    try:
        server, _ = create_gui_http_server(arc_path=arc_path, zen_path=zen_path, port=port)
    except OSError as bind_exc:
        is_in_use = bind_exc.errno in (errno.EADDRINUSE, getattr(errno, "WSAEADDRINUSE", 10048))
        if port > 0 and is_in_use:
            existing_url = f"http://127.0.0.1:{port}/"
            html_probe = ""
            probe_ver = ""
            health_pid: Optional[int] = None
            try:
                import urllib.request
                with urllib.request.urlopen(existing_url + "api/health", timeout=1.5) as h_resp:
                    h_obj = json.loads(h_resp.read(4096).decode("utf-8", errors="ignore"))
                    if isinstance(h_obj, dict) and h_obj.get("app") == "browser-sessions":
                        html_probe = "browser-sessions"
                        probe_ver = str(h_obj.get("version") or "")
                        raw_hpid = h_obj.get("pid")
                        if isinstance(raw_hpid, int) and raw_hpid > 0:
                            health_pid = raw_hpid
            except Exception:
                pass
            if not html_probe:
                try:
                    import urllib.request
                    with urllib.request.urlopen(existing_url, timeout=2) as resp:
                        cand_html = resp.read(8192).decode("utf-8", errors="ignore")
                        if "let TOKEN =" in cand_html and "browser-sessions" in cand_html:
                            html_probe = cand_html
                except Exception:
                    html_probe = ""
            if "browser-sessions" in html_probe:
                if probe_ver == TOOL_VERSION or f"v{TOOL_VERSION}" in html_probe:
                    print(f"检测到本地迁移工作台 (v{TOOL_VERSION}) 已在运行，直接复用: {existing_url}", flush=True)
                    if open_browser:
                        webbrowser.open(existing_url)
                    return 0
                rebound = False
                if os.name != "nt" and health_pid is not None and health_pid != os.getpid():
                    try:
                        ps_r = subprocess.run(["/bin/ps", "-p", str(health_pid), "-o", "command="], capture_output=True, text=True, timeout=1.5)
                        cmd_line = (ps_r.stdout or "").lower()
                        owns_listen_port = False
                        for lsof_bin in ("/usr/sbin/lsof", "lsof"):
                            try:
                                lr = subprocess.run(
                                    [lsof_bin, "-nP", "-a", "-p", str(health_pid), f"-iTCP:{port}", "-sTCP:LISTEN", "-Fp"],
                                    capture_output=True, text=True, timeout=1.5,
                                )
                                if f"p{health_pid}" in (lr.stdout or "").splitlines():
                                    owns_listen_port = True
                                    break
                            except Exception:
                                continue
                        has_script_tok = any(tok in cmd_line for tok in ("browser_sessions", "arc2zen_cookies", "chromium2firefox_sessions"))
                        if owns_listen_port and ("python" in cmd_line or has_script_tok):
                            os.kill(health_pid, signal.SIGTERM)
                            for _ in range(15):
                                time.sleep(0.1)
                                try:
                                    server, _ = create_gui_http_server(arc_path=arc_path, zen_path=zen_path, port=port)
                                    rebound = True
                                    break
                                except OSError:
                                    continue
                    except Exception:
                        rebound = False
                if not rebound:
                    server, _ = create_gui_http_server(arc_path=arc_path, zen_path=zen_path, port=0)
            else:
                raise
        else:
            raise
    actual_port = server.server_address[1]
    url = f"http://127.0.0.1:{actual_port}/"
    print(f"已启动本地可视化站点筛选迁移工作台: {url}", flush=True)
    print("按 Ctrl+C 可随时停止服务。", flush=True)
    if open_browser:
        try:
            webbrowser.open(url)
        except Exception:
            pass
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\n已关闭本地迁移工作台。")
    finally:
        server.server_close()
    return 0


def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="browser_sessions.py",
        description="Chromium ↔ Firefox 全向登录会话互导与便携会话包 (.json / .psb) 导入/导出工作台。",
    )
    parser.add_argument(
        "--source", "--arc", dest="arc",
        help="来源浏览器 ID (helium/ego-lite/arc/chrome/dia/comet/tabbit/brave/edge/vivaldi/opera/zen/firefox/floorp/librewolf/waterfox) 或自定义目录",
    )
    parser.add_argument(
        "--target", "--zen", dest="zen",
        help="目标浏览器 ID (ego-lite/helium/arc/chrome/brave/edge/zen/firefox/floorp/librewolf/waterfox) 或自定义目录",
    )
    parser.add_argument(
        "--target-profile", "--zen-profile", dest="zen_profile",
        help="当目标浏览器存在多个 Profile 时指定名称或目录名",
    )
    parser.add_argument("--gui", action="store_true", help="启动本地浏览器可视化站点筛选与迁移工作台 (127.0.0.1)")
    parser.add_argument("--port", type=int, default=0, help="配合 --gui 指定本地监听端口 (默认随机空闲端口)")
    parser.add_argument("--no-open", action="store_true", help="配合 --gui 启动时不自动弹出浏览器窗口")
    parser.add_argument("--from-bundle", help="从导出的便携会话包文件 (.json / .psb) 读取作为迁移来源")
    parser.add_argument("--bundle-passphrase", help="便携会话包保护口令（可选）")
    parser.add_argument("--version", action="version", version=f"%(prog)s {TOOL_VERSION}")

    sub = parser.add_subparsers(dest="command")

    p_scan = sub.add_parser("scan", help="扫描本地来源与目标浏览器配置及容器对齐映射（不触发钥匙串弹窗）")
    p_scan.add_argument("--json", action="store_true", help="以 JSON 输出扫描结果")

    p_sites = sub.add_parser("sites", help="免钥匙串列出来源浏览器内所有有效站点 (Cookie + Local Storage)、登录凭证标记及与目标浏览器的对比状态")
    p_sites.add_argument("--only-auth", action="store_true", help="仅显示疑似含有登录凭证 (Cookie 或 Local Storage) 的站点")
    p_sites.add_argument("--only-ls", action="store_true", help="仅显示含有 Local Storage 数据的站点")
    p_sites.add_argument("--missing-in-zen", action="store_true", help="仅显示目标浏览器当前尚未收录的站点")
    p_sites.add_argument("--hide-trackers", action="store_true", help="隐藏纯广告/统计追踪域名")
    p_sites.add_argument("--search", help="按域名、Cookie 名或 Local Storage 键名关键字过滤")
    p_sites.add_argument("--limit", type=int, default=60, help="终端表格最多显示行数 (0 表示不限制，默认 60)")
    p_sites.add_argument("--json", action="store_true", help="以 JSON 输出站点目录（不含任何敏感值）")

    p_exts = sub.add_parser("extensions", help="免钥匙串列出来源浏览器或会话包内的已安装拓展、本地配置键数与跨端匹配安装方案")
    p_exts.add_argument("--only-with-config", action="store_true", help="仅显示含有本地配置 (storage.local / sync / IndexedDB) 的拓展")
    p_exts.add_argument("--missing-in-target", action="store_true", help="仅显示目标浏览器尚未安装的拓展")
    p_exts.add_argument("--search", help="按拓展名称或 ID 过滤")
    p_exts.add_argument("--json", action="store_true", help="以 JSON 输出拓展目录")

    p_imp = sub.add_parser("import", help="读取来源浏览器或会话包的 Cookie、Local Storage 及拓展+配置并导入目标浏览器")
    p_imp.add_argument("--dry-run", action="store_true", help="仅在内存中预演解密与冲突统计，不写入目标浏览器")
    p_imp.add_argument("--yes", "-y", action="store_true", help="跳过交互确认直接执行")
    p_imp.add_argument("--quit-target", "--quit-zen", dest="quit_zen", action="store_true", help="若目标浏览器正在运行，先自动优雅退出并在导入完成后自动重启")
    p_imp.add_argument("--no-relaunch", action="store_true", help="配合 --quit-target 使用：仅关闭目标浏览器，导入完成后不自动重启")
    p_imp.add_argument("--open-target", action="store_true", help="导入完成后自动启动目标浏览器（即使导入前未运行）")
    p_imp.add_argument("--source-profile", "--arc-profile", dest="arc_profile", action="append", default=[], help="仅导入指定的来源 Profile（支持 Chromium、Firefox/Gecko 及会话包）")
    p_imp.add_argument("--domain", action="append", default=[], help="仅导入匹配的站点域名及其子域名 (可重复或逗号分隔)")
    p_imp.add_argument("--exclude-domain", action="append", default=[], help="排除匹配的站点域名及其子域名")
    p_imp.add_argument("--only-auth-sites", action="store_true", help="仅导入包含登录凭证特征 (Cookie 或 Local Storage) 的站点")
    p_imp.add_argument("--skip-trackers", action="store_true", help="自动跳过纯广告/统计追踪域名")
    p_imp.add_argument(
        "--conflict",
        choices=("overwrite", "newer", "skip"),
        default="overwrite",
        help="写入冲突策略: overwrite=整站原子覆盖并清理旧残余(默认，防登录态撕裂), newer=整站活跃时间较新时替换, skip=仅补缺失",
    )
    p_imp.add_argument("--container-map", help="手动指定来源 Profile 到目标 Gecko userContextId 的映射")
    p_imp.add_argument("--single-container", type=int, help="将所有选中的来源 Profile 统一导入同一个目标 userContextId")
    p_imp.add_argument("--no-auto-containers", action="store_true", help="禁止为额外的来源 Profile 自动创建新的目标容器")
    p_imp.add_argument("--include-session", action="store_true", help="同时迁移无固定过期时间的会话级 Cookie")
    p_imp.add_argument("--no-cookies", action="store_true", help="跳过 Cookie 解密与迁移（仅迁移 Local Storage & Firebase IDB 并清理目标 WAF 脏指纹）")
    p_imp.add_argument("--no-local-storage", action="store_true", help="跳过 Local Storage 与 Firebase IndexedDB 迁移（仅迁移 HTTP Cookie）")
    p_imp.add_argument("--keep-waf-cookies", action="store_true", help="保留 cf_clearance / __cf_bm 等绑定浏览器指纹的瞬态 WAF Cookie（默认自动剥离防 403）")
    p_imp.add_argument("--no-sso-link", action="store_true", help="按 --domain 过滤时禁止自动联动 SSO 关联认证主域（如 chatgpt.com <-> openai.com）")
    p_imp.add_argument("--session-ttl-hours", type=float, default=24.0, help="会话 Cookie 的缓冲有效期小时数")
    p_imp.add_argument("--partitioned", choices=("convert", "skip"), default="convert", help="CHIPS 分区 Cookie 处理方式")
    p_imp.add_argument("--include-extensions", "--with-extensions", dest="include_extensions", action="store_true", help="一键同步导入拓展本体与对应的本地配置 (storage.local / sync / Stylus & Violentmonkey 脚本库)")
    p_imp.add_argument("--only-extensions", action="store_true", help="仅导入拓展与对应配置（跳过站点 Cookie 与网页 Local Storage，不触发钥匙串）")
    p_imp.add_argument("--extension", action="append", default=[], help="仅导入指定 ID 或名称的拓展 (可重复或逗号分隔)")
    p_imp.add_argument("--no-extension-install", action="store_true", help="仅同步目标浏览器已安装拓展的配置，不自动安装缺失拓展包")
    p_imp.add_argument("--json", action="store_true", help="以 JSON 输出导入统计报告（不含任何敏感值）")

    p_exp = sub.add_parser("export", help="将任意 Chromium 或 Firefox/Gecko 浏览器的登录会话与拓展配置导出为便携文件 (.json / .psb)")
    p_exp.add_argument("--output", "-o", required=True, help="导出文件路径 (如 sessions.json)")
    p_exp.add_argument("--source-profile", "--arc-profile", dest="arc_profile", action="append", default=[], help="仅导出指定来源 Profile")
    p_exp.add_argument("--domain", action="append", default=[], help="仅导出匹配的站点域名")
    p_exp.add_argument("--exclude-domain", action="append", default=[], help="排除匹配的站点域名")
    p_exp.add_argument("--only-auth-sites", action="store_true", help="仅导出含登录凭证特征的站点")
    p_exp.add_argument("--skip-trackers", action="store_true", help="跳过纯追踪域名")
    p_exp.add_argument("--no-session", action="store_true", help="排除无固定过期时间的会话级记录")
    p_exp.add_argument("--no-cookies", action="store_true", help="跳过 HTTP Cookie")
    p_exp.add_argument("--no-local-storage", action="store_true", help="跳过 Local Storage 与 Firebase IDB")
    p_exp.add_argument("--include-extensions", "--with-extensions", dest="include_extensions", action="store_true", help="连同已安装拓展与对应配置一并导出到便携文件")
    p_exp.add_argument("--only-extensions", action="store_true", help="仅导出拓展与对应配置（不含网页 Cookie/LS）")
    p_exp.add_argument("--extension", action="append", default=[], help="仅导出指定 ID 或名称的拓展 (可重复或逗号分隔)")
    p_exp.add_argument("--keep-waf-cookies", action="store_true", help="保留瞬态 WAF 记录")
    p_exp.add_argument("--no-sso-link", action="store_true", help="禁止自动联动 SSO 关联主域")

    p_rb = sub.add_parser("rollback", help="一键回滚目标浏览器的 Cookie、Local Storage、IndexedDB 与容器配置到导入前备份")
    p_rb.add_argument("--backup-dir", help="指定具体备份目录（默认恢复最新一次备份）")
    p_rb.add_argument("--list", action="store_true", help="仅列出所有历史备份")
    p_rb.add_argument("--quit-target", "--quit-zen", dest="quit_zen", action="store_true", help="回滚前自动优雅退出运行中的目标浏览器，并在回滚完成后自动重启")
    p_rb.add_argument("--no-relaunch", action="store_true", help="配合 --quit-target 使用：回滚完成后不自动重启目标浏览器")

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

    def _resolve_cli_pair(src_arg: Any, tgt_arg: Any) -> Tuple[ResolvedEndpoint, ResolvedEndpoint]:
        if src_arg and not tgt_arg:
            s = resolve_any_endpoint(src_arg, for_source=True)
            t = resolve_any_endpoint(None, prefer_engine=("gecko" if s.engine == "chromium" else None), exclude_id=s.browser_id)
            return s, t
        if tgt_arg and not src_arg:
            t = resolve_any_endpoint(tgt_arg)
            s = resolve_any_endpoint(None, exclude_id=t.browser_id, for_source=True)
            return s, t
        if src_arg and tgt_arg:
            return resolve_any_endpoint(src_arg, for_source=True), resolve_any_endpoint(tgt_arg)
        s = resolve_any_endpoint(None, for_source=True)
        t = resolve_any_endpoint(None, prefer_engine=("gecko" if s.engine == "chromium" else None), exclude_id=s.browser_id)
        return s, t

    try:
        def _read_cli_bundle(bundle_path: str, passphrase: Optional[str]) -> Dict[str, Any]:
            bp = Path(bundle_path).expanduser()
            try:
                raw_b = bp.read_bytes()
            except OSError as exc:
                raise MigrationError(f"无法读取会话包文件 ({bp}): {exc}", "bundle_read_failed") from exc
            return deserialize_session_bundle_bytes(raw_b, passphrase=passphrase)

        if args.from_bundle and args.command in (None, "scan", "rollback"):
            raise MigrationError("`--from-bundle` 仅支持搭配 `sites`、`extensions`、`import` 或 `export` 子命令使用。", "invalid_args")

        if args.command is None:
            s_ep, t_ep = _resolve_cli_pair(args.arc, args.zen)
            if s_ep.engine == "chromium" and t_ep.engine == "gecko":
                sel_zen = select_zen_profile(t_ep.gecko_profiles, args.zen_profile)
                mappings = build_profile_mappings(s_ep.chromium_profiles, sel_zen)
                print_scan_overview(
                    s_ep.root_path,
                    s_ep.chromium_profiles,
                    t_ep.gecko_profiles,
                    sel_zen,
                    mappings,
                    source_name=s_ep.display_name,
                    target_name=t_ep.display_name,
                )
            else:
                tgt_path = (
                    str(select_zen_profile(t_ep.gecko_profiles, args.zen_profile).path)
                    if t_ep.engine == "gecko"
                    else str(select_chromium_profile(t_ep.chromium_profiles, args.zen_profile).profile_dir)
                )
                print("=" * 78)
                print(f"  browser-sessions v{TOOL_VERSION} — 跨浏览器全向登录会话互导工作台")
                print("=" * 78)
                print(f"  来源浏览器: {s_ep.display_name} ({s_ep.engine}) -> {s_ep.root_path}")
                print(f"  目标浏览器: {t_ep.display_name} ({t_ep.engine}) -> {tgt_path}")
                print("=" * 78 + "\n")

            if not sys.stdin.isatty():
                print("提示: 可使用 `--gui` 打开可视化工作台，或使用 `sites`、`scan`、`import`、`export`、`rollback` 子命令。")
                return 0

            mode = input("请选择操作: [1] 启动可视化工作台 (--gui, 推荐)  [2] 终端全量预演并导入  [q] 退出 (默认 1): ").strip().lower()
            if mode in ("", "1", "g", "gui"):
                return launch_local_gui(arc_path=args.arc, zen_path=args.zen)
            if mode == "q":
                return 0

            dry_rep = run_universal_session_migration(
                source_selector=args.arc,
                target_selector=args.zen,
                target_profile_selector=args.zen_profile,
                dry_run=True,
            )
            print_import_report(dry_rep)
            go = input(f"确认立即备份 {t_ep.display_name} 并正式导入以上登录会话吗? [y/N]: ").strip().lower()
            if go not in ("y", "yes"):
                print("已取消写入。")
                return 0
            rep = run_universal_session_migration(
                source_selector=args.arc,
                target_selector=args.zen,
                target_profile_selector=args.zen_profile,
                dry_run=False,
                quit_target=True,
                relaunch_target=True,
            )
            print_import_report(rep)
            return 0

        if args.command == "scan":
            s_ep, t_ep = _resolve_cli_pair(args.arc, args.zen)
            if s_ep.engine == "chromium" and t_ep.engine == "gecko":
                sel_zen = select_zen_profile(t_ep.gecko_profiles, args.zen_profile)
                mappings = build_profile_mappings(s_ep.chromium_profiles, sel_zen)
                if args.json:
                    payload = {
                        "source_browser": s_ep.display_name,
                        "source_engine": s_ep.engine,
                        "arc_root": str(s_ep.root_path),
                        "arc_profiles": [
                            {
                                "dir_name": p.dir_name,
                                "display_name": p.display_name,
                                "account_email": p.account_email,
                                "spaces": p.space_names,
                                "total_rows": p.total_rows,
                                "encrypted_rows": p.encrypted_rows,
                                "ls_origins_count": p.ls_origins_count,
                                "ls_keys_count": p.ls_keys_count,
                            }
                            for p in s_ep.chromium_profiles
                        ],
                        "target_browser": t_ep.display_name,
                        "target_engine": t_ep.engine,
                        "selected_zen_profile": str(sel_zen.path),
                        "zen_schema_version": sel_zen.schema_version,
                        "zen_running": is_zen_running(sel_zen.path),
                        "mappings": [dataclasses.asdict(m) for m in mappings],
                    }
                    print(_json_dumps_utf8_safe(payload, indent=2))
                else:
                    print_scan_overview(
                        s_ep.root_path,
                        s_ep.chromium_profiles,
                        t_ep.gecko_profiles,
                        sel_zen,
                        mappings,
                        source_name=s_ep.display_name,
                        target_name=t_ep.display_name,
                    )
                return 0

            tgt_path = (
                str(select_zen_profile(t_ep.gecko_profiles, args.zen_profile).path)
                if t_ep.engine == "gecko"
                else str(select_chromium_profile(t_ep.chromium_profiles, args.zen_profile).profile_dir)
            )
            tgt_run = (
                is_zen_running(Path(tgt_path))
                if t_ep.engine == "gecko"
                else is_chromium_running(t_ep.root_path, t_ep.chromium_spec)
            )
            src_list = (
                [
                    {"dir_name": p.dir_name, "display_name": p.display_name, "total_rows": p.total_rows, "ls_origins_count": p.ls_origins_count, "ls_keys_count": p.ls_keys_count}
                    for p in s_ep.chromium_profiles
                ]
                if s_ep.engine == "chromium"
                else [
                    {"dir_name": g.name, "display_name": g.name, "path": str(g.path), "schema_version": g.schema_version}
                    for g in s_ep.gecko_profiles
                ]
            )
            payload_any = {
                "source_browser": s_ep.display_name,
                "source_engine": s_ep.engine,
                "source_root": str(s_ep.root_path),
                "source_profiles": src_list,
                "target_browser": t_ep.display_name,
                "target_engine": t_ep.engine,
                "target_profile": tgt_path,
                "target_running": tgt_run,
            }
            if args.json:
                print(_json_dumps_utf8_safe(payload_any, indent=2))
            else:
                print(f"来源浏览器: {s_ep.display_name} ({s_ep.engine}) -> {s_ep.root_path}")
                for sp in src_list:
                    print(f"  - {sp['display_name']} ({sp['dir_name']})")
                print(f"目标浏览器: {t_ep.display_name} ({t_ep.engine}) -> {tgt_path} [{'运行中' if tgt_run else '已关闭'}]")
            return 0

        if args.command == "sites":
            b_in = _read_cli_bundle(args.from_bundle, args.bundle_passphrase) if args.from_bundle else None
            if b_in:
                s_ep = None
                try:
                    t_ep = resolve_any_endpoint(args.zen, prefer_engine="gecko")
                except MigrationError:
                    t_ep = None
            else:
                try:
                    s_ep, t_ep = _resolve_cli_pair(args.arc, args.zen)
                except MigrationError:
                    s_ep = resolve_any_endpoint(args.arc, for_source=True)
                    t_ep = None
            catalog = scan_any_site_catalog(s_ep, target_ep=t_ep, target_profile_selector=args.zen_profile, bundle_data=b_in)
            if args.only_auth:
                catalog = [s for s in catalog if s.has_auth_signal]
            if args.only_ls:
                catalog = [s for s in catalog if s.ls_key_count > 0]
            if args.missing_in_zen:
                catalog = [s for s in catalog if s.zen_existing_count == 0 and s.zen_ls_key_count == 0 and not s.zen_idb_exists]
            if args.hide_trackers:
                catalog = [s for s in catalog if not s.is_tracker_domain]
            if args.search:
                kw = args.search.strip().lower()
                catalog = [
                    s for s in catalog
                    if kw in s.base_domain.lower()
                    or any(kw in h.lower() for h in s.hosts)
                    or any(kw in n.lower() for n in s.cookie_names)
                    or any(kw in k.lower() for k in s.ls_auth_keys)
                ]
            if args.json:
                print(_json_dumps_utf8_safe([dataclasses.asdict(s) for s in catalog], indent=2))
            else:
                print_sites_table(
                    catalog,
                    limit=args.limit,
                    source_name=(s_ep.display_name if s_ep else "会话包"),
                    target_name=(t_ep.display_name if t_ep else "目标"),
                )
            return 0

        if args.command == "extensions":
            b_in = _read_cli_bundle(args.from_bundle, args.bundle_passphrase) if args.from_bundle else None
            if b_in:
                s_ep = None
                try:
                    t_ep = resolve_any_endpoint(args.zen, prefer_engine="gecko")
                except MigrationError:
                    t_ep = None
            else:
                try:
                    s_ep, t_ep = _resolve_cli_pair(args.arc, args.zen)
                except MigrationError:
                    s_ep = resolve_any_endpoint(args.arc, for_source=True)
                    t_ep = None
            ext_cat = scan_any_extension_catalog(s_ep, target_ep=t_ep, target_profile_selector=args.zen_profile, bundle_data=b_in)
            if args.only_with_config:
                ext_cat = [e for e in ext_cat if e.has_config]
            if args.missing_in_target:
                ext_cat = [e for e in ext_cat if not e.target_installed]
            if args.search:
                kw = args.search.strip().lower()
                ext_cat = [e for e in ext_cat if kw in e.name.lower() or kw in e.source_id.lower() or (e.target_id and kw in e.target_id.lower())]
            if args.json:
                print(_json_dumps_utf8_safe([dataclasses.asdict(e) for e in ext_cat], indent=2))
            else:
                print_extensions_table(
                    ext_cat,
                    source_name=(s_ep.display_name if s_ep else "会话包"),
                    target_name=(t_ep.display_name if t_ep else "目标"),
                )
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
                confirm = input("确认备份目标浏览器并执行导入吗? [y/N]: ").strip().lower()
                if confirm not in ("y", "yes"):
                    print("已取消。")
                    return 0

            ext_filters: List[str] = [x.strip() for item in args.extension for x in item.split(",") if x.strip()]
            inc_exts_cli = bool(args.include_extensions or args.only_extensions or ext_filters)
            inc_ck_cli = False if args.only_extensions else (not args.no_cookies)
            inc_ls_cli = False if args.only_extensions else (not args.no_local_storage)

            b_in = _read_cli_bundle(args.from_bundle, args.bundle_passphrase) if args.from_bundle else None
            rep = run_cookie_migration(
                arc_path=args.arc,
                zen_path=args.zen,
                zen_profile_selector=args.zen_profile,
                arc_profile_filters=args.arc_profile,
                bundle_data=b_in,
                domain_filters=domains,
                exclude_domain_filters=excl_domains,
                only_auth_sites=args.only_auth_sites,
                skip_tracker_domains=args.skip_trackers,
                container_map=cmap,
                single_container=args.single_container,
                auto_create_containers=not args.no_auto_containers,
                conflict_policy=args.conflict,
                include_cookies=inc_ck_cli,
                include_session=args.include_session,
                include_local_storage=inc_ls_cli,
                include_extensions=inc_exts_cli,
                selected_extension_ids=(ext_filters if ext_filters else None),
                install_missing_extensions=not args.no_extension_install,
                strip_waf_cookies=not args.keep_waf_cookies,
                auto_link_sso=not args.no_sso_link,
                session_ttl_hours=args.session_ttl_hours,
                partitioned_mode=args.partitioned,
                dry_run=args.dry_run,
                quit_zen=args.quit_zen,
                relaunch_target=not args.no_relaunch,
                open_target_after=args.open_target,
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
                            "target_was_running": rep.target_was_running,
                            "target_relaunched": rep.target_relaunched,
                            "totals": rep.summary_totals(),
                            "profile_stats": [dataclasses.asdict(s) for s in rep.profile_stats],
                            "extension_results": rep.extension_results,
                        },
                        indent=2,
                        ensure_ascii=False,
                    )
                )
            else:
                print_import_report(rep)
            return 0

        if args.command == "export":
            domains_e = [x.strip() for item in args.domain for x in item.split(",") if x.strip()]
            excl_e = [x.strip() for item in args.exclude_domain for x in item.split(",") if x.strip()]
            ext_e = [x.strip() for item in args.extension for x in item.split(",") if x.strip()]
            inc_ext_e = bool(args.include_extensions or args.only_extensions or ext_e)
            if args.from_bundle:
                b_in_exp = _read_cli_bundle(args.from_bundle, args.bundle_passphrase)
                sel_bds_e: Optional[List[str]] = None
                if domains_e or excl_e or args.only_auth_sites or args.skip_trackers:
                    cat_e = scan_any_site_catalog(None, source_profile_filters=args.arc_profile, bundle_data=b_in_exp)
                    sel_bds_e = [
                        e.base_domain
                        for e in cat_e
                        if (not args.only_auth_sites or e.has_auth_signal)
                        and (not args.skip_trackers or not e.is_tracker_domain)
                        and domain_matches_filter(e.base_domain, domains_e, excl_e)
                    ]
                b_dict = filter_bundle_dict_for_export(
                    b_in_exp,
                    source_profile_filters=args.arc_profile,
                    selected_base_domains=sel_bds_e,
                    include_cookies=False if args.only_extensions else (not args.no_cookies),
                    include_session=not args.no_session,
                    include_local_storage=False if args.only_extensions else (not args.no_local_storage),
                    include_extensions=inc_ext_e,
                    selected_extension_ids=(ext_e if ext_e else None),
                    strip_waf_cookies=not args.keep_waf_cookies,
                    auto_link_sso=not args.no_sso_link,
                )
            else:
                b_dict = export_sessions_to_bundle_dict(
                    source_selector=args.arc,
                    source_profile_filters=args.arc_profile,
                    domain_filters=domains_e,
                    exclude_domain_filters=excl_e,
                    only_auth_sites=args.only_auth_sites,
                    skip_tracker_domains=args.skip_trackers,
                    include_cookies=False if args.only_extensions else (not args.no_cookies),
                    include_session=not args.no_session,
                    include_local_storage=False if args.only_extensions else (not args.no_local_storage),
                    include_extensions=inc_ext_e,
                    selected_extension_ids=(ext_e if ext_e else None),
                    strip_waf_cookies=not args.keep_waf_cookies,
                    auto_link_sso=not args.no_sso_link,
                )
            saved_p = write_session_bundle_file(Path(args.output), b_dict, passphrase=args.bundle_passphrase)
            p_cnt = len(b_dict.get("profiles") or [])
            ck_cnt = sum(len(p.get("cookies") or []) for p in (b_dict.get("profiles") or []))
            ls_cnt = sum(len(p.get("local_storage") or {}) for p in (b_dict.get("profiles") or []))
            ext_cnt = len(b_dict.get("extensions") or [])
            ext_tag = f", {ext_cnt} 个拓展+配置" if ext_cnt else ""
            print(f"已导出会话包 ({p_cnt} 个配置, {ck_cnt} 条记录, {ls_cnt} 个 LS 源{ext_tag}): {saved_p}")
            return 0

        if args.command == "rollback":
            t_ep = resolve_any_endpoint(args.zen, prefer_engine="gecko")
            if args.list:
                if t_ep.engine == "gecko":
                    zp = select_zen_profile(t_ep.gecko_profiles, args.zen_profile)
                    bks, t_path = list_zen_backups(zp), zp.path
                else:
                    cp = select_chromium_profile(t_ep.chromium_profiles, args.zen_profile)
                    bks, t_path = list_chromium_backups(cp.profile_dir), cp.profile_dir
                if not bks:
                    print(f"目标配置 ({t_path}) 暂无备份记录。")
                else:
                    print(f"可用备份列表 ({t_path}):")
                    for b in bks:
                        print(f"  - {b}")
                return 0
            target_bk = Path(args.backup_dir).expanduser().resolve() if args.backup_dir else None
            restored, did_relaunch = rollback_any_target_with_status(
                args.zen,
                target_profile_selector=args.zen_profile,
                backup_dir=target_bk,
                quit_target=args.quit_zen,
                relaunch_target=not args.no_relaunch,
            )
            relaunch_msg = "（已自动重启目标浏览器）" if did_relaunch else ""
            print(f"已成功从备份恢复目标浏览器配置: {restored}{relaunch_msg}")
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
