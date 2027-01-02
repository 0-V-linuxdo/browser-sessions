#!/usr/bin/env python3
"""Zero-dependency unit & integration test suite for browser_sessions.py v0.1.0 (Multi-Browser Chromium->Gecko + WAF Strip + Firebase IDB + Telegram Dual-Client + SSO + Viewport CSS)."""

from __future__ import annotations

import ctypes
import ctypes.util
import hashlib
import importlib.util
import json
import shutil
import sqlite3
import struct
import subprocess
import sys
import tempfile
import threading
import time
import unittest
import urllib.error
import urllib.request
from pathlib import Path


sys.path.insert(0, str(Path(__file__).resolve().parent))
SCRIPT_PATH = Path(__file__).resolve().parent / "browser_sessions.py"
spec = importlib.util.spec_from_file_location("browser_sessions", SCRIPT_PATH)
assert spec and spec.loader
mod = importlib.util.module_from_spec(spec)
sys.modules["browser_sessions"] = mod
spec.loader.exec_module(mod)


def _aes128_cbc_encrypt_stdlib(key: bytes, iv: bytes, padded: bytes) -> bytes:
    if sys.platform == "darwin":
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
        k_buf = ctypes.create_string_buffer(key, len(key))
        iv_buf = ctypes.create_string_buffer(iv, len(iv))
        in_buf = ctypes.create_string_buffer(padded, len(padded))
        out_buf = ctypes.create_string_buffer(len(padded))
        moved = ctypes.c_size_t(0)
        rc = cc_crypt(0, 0, 0, k_buf, len(key), iv_buf, in_buf, len(padded), out_buf, len(padded), ctypes.byref(moved))
        assert rc == 0, f"CCCrypt encrypt failed: {rc}"
        return out_buf.raw[: moved.value]

    proc = subprocess.run(
        ["openssl", "enc", "-aes-128-cbc", "-e", "-K", key.hex(), "-iv", iv.hex(), "-nopad"],
        input=padded,
        capture_output=True,
        check=True,
    )
    return proc.stdout


def encrypt_chromium_v10(passphrase: str, host_key: str, value: str, v24_hash: bool = True) -> bytes:
    key = hashlib.pbkdf2_hmac("sha1", passphrase.encode("utf-8"), b"saltysalt", 1003, dklen=16)
    payload = value.encode("utf-8")
    if v24_hash:
        payload = hashlib.sha256(host_key.encode("utf-8")).digest() + payload
    pad_len = 16 - (len(payload) % 16)
    padded = payload + bytes([pad_len]) * pad_len
    return b"v10" + _aes128_cbc_encrypt_stdlib(key, b" " * 16, padded)


def compress_mozlz4_literals(raw: bytes) -> bytes:
    out = bytearray(b"mozLz40\x00")
    out.extend(struct.pack("<I", len(raw)))
    n = len(raw)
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


class Arc2ZenCookiesTests(unittest.TestCase):
    def setUp(self) -> None:
        import unittest.mock

        def _forbid_real_macos_keychain(_vault_self, cmd):
            raise AssertionError(f"Unit tests MUST NOT invoke real macOS /usr/bin/security Keychain: {cmd!r}")

        self._kc_guard_patcher = unittest.mock.patch.object(
            mod.EphemeralArcKeyVault, "_exec_macos_security_cmd", _forbid_real_macos_keychain
        )
        self._kc_guard_patcher.start()
        self.addCleanup(self._kc_guard_patcher.stop)
        self.tmp = tempfile.TemporaryDirectory(prefix="arc2zen_ut_")
        self.root = Path(self.tmp.name)
        self.passphrase = "test-arc-safe-storage-passphrase"
        self.arc_root = self.root / "Arc"
        self.zen_root = self.root / "zen"
        self._build_fixtures()

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def _chromium_ts(self, unix_sec: float) -> int:
        return int(unix_sec * 1_000_000) + mod.CHROMIUM_EPOCH_OFFSET_US

    def _create_arc_db(self, path: Path, rows: list[tuple]) -> None:
        path.parent.mkdir(parents=True, exist_ok=True)
        conn = sqlite3.connect(str(path))
        conn.executescript(
            """
            PRAGMA journal_mode = WAL;
            CREATE TABLE meta (key LONGVARCHAR NOT NULL UNIQUE PRIMARY KEY, value LONGVARCHAR);
            INSERT INTO meta VALUES ('version', '24');
            CREATE TABLE cookies (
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
                last_update_utc INTEGER NOT NULL
            );
            """
        )
        conn.executemany("INSERT INTO cookies VALUES (?,?,?,?,?,?,?,?,?,?,?,?,1,1,?,?,443,?)", rows)
        conn.commit()
        conn.close()

    def _build_fixtures(self) -> None:
        ud = self.arc_root / "User Data"
        ud.mkdir(parents=True)
        (ud / "Local State").write_text(
            json.dumps(
                {
                    "profile": {
                        "info_cache": {
                            "Default": {"name": "Personal"},
                            "Profile 1": {"name": "Work"},
                            "Profile 2": {"name": "Lab"},
                        }
                    }
                }
            ),
            encoding="utf-8",
        )
        (self.arc_root / "StorableSidebar.json").write_text(
            json.dumps(
                {
                    "sidebar": {
                        "containers": [
                            {"global": {}},
                            {"littleBrowser": {}, "spaces": ["lb", {"title": "IgnoreMe", "profile": {"default": True}}]},
                            {
                                "spaces": [
                                    "s1", {"title": "Home", "profile": {"default": True}},
                                    "s2", {"title": "Corp", "profile": {"custom": {"_0": {"directoryBasename": "Profile 1"}}}},
                                    "s3", {"title": "LabSpace", "profile": {"custom": {"_0": {"directoryBasename": "Profile 2"}}}},
                                ]
                            },
                        ]
                    }
                }
            ),
            encoding="utf-8",
        )

        now = time.time()
        fut = self._chromium_ts(now + 86400 * 30)
        past = self._chromium_ts(now - 3600)
        c_ts = self._chromium_ts(now - 7200)
        u_ts = self._chromium_ts(now - 30)

        self._create_arc_db(
            ud / "Default" / "Network" / "Cookies",
            [
                (c_ts, ".github.com", "", "user_session", "", encrypt_chromium_v10(self.passphrase, ".github.com", "gh_personal"), "/", fut, 1, 1, u_ts, 1, -1, 2, u_ts),
                (c_ts, "gist.github.com", "", "empty_c", "", encrypt_chromium_v10(self.passphrase, "gist.github.com", ""), "/", fut, 1, 0, u_ts, 1, 1, 2, u_ts),
                (c_ts, ".github.com", "", "ambig", "plain", encrypt_chromium_v10(self.passphrase, ".github.com", "enc"), "/", fut, 1, 1, u_ts, 1, 1, 2, u_ts),
                (c_ts, ".github.com", "", "tampered", "", encrypt_chromium_v10(self.passphrase, ".other.com", "steal"), "/", fut, 1, 1, u_ts, 1, 1, 2, u_ts),
                (c_ts, ".github.com", "", "expired", "", encrypt_chromium_v10(self.passphrase, ".github.com", "old"), "/", past, 1, 1, c_ts, 1, 1, 2, c_ts),
                (c_ts, ".google.com", "https://www.youtube.com", "NID_P", "", encrypt_chromium_v10(self.passphrase, ".google.com", "yt_part"), "/", fut, 1, 1, u_ts, 1, 0, 2, u_ts),
                # Pure tracker domain (should be flagged is_tracker_domain=True)
                (c_ts, ".doubleclick.net", "", "IDE", "", encrypt_chromium_v10(self.passphrase, ".doubleclick.net", "ad_id"), "/", fut, 1, 0, u_ts, 1, 0, 2, u_ts),
            ],
        )
        self._create_arc_db(
            ud / "Profile 1" / "Network" / "Cookies",
            [
                (c_ts, ".github.com", "", "user_session", "", encrypt_chromium_v10(self.passphrase, ".github.com", "gh_work"), "/", fut, 1, 1, u_ts, 1, 1, 2, u_ts),
            ],
        )
        self._create_arc_db(
            ud / "Profile 2" / "Cookies",
            [
                (c_ts, ".linear.app", "", "session_token", "", encrypt_chromium_v10(self.passphrase, ".linear.app", "lin_lab"), "/", fut, 1, 1, u_ts, 1, 2, 2, u_ts),
            ],
        )

        zp = self.zen_root / "Profiles" / "z123.Default (release)"
        zp.mkdir(parents=True)
        self.zen_prof_dir = zp
        (self.zen_root / "installs.ini").write_text("[ABCD1234]\nDefault=Profiles/z123.Default (release)\nLocked=1\n", encoding="utf-8")
        (self.zen_root / "profiles.ini").write_text(
            "[Profile0]\nName=Default (release)\nIsRelative=1\nPath=Profiles/z123.Default (release)\n",
            encoding="utf-8",
        )
        (zp / "containers.json").write_text(
            json.dumps(
                {
                    "version": 5,
                    "lastUserContextId": 2,
                    "identities": [
                        {"userContextId": 2, "public": True, "icon": "briefcase", "color": "orange", "name": "Work"},
                        {"userContextId": 5, "public": False, "name": "userContextIdInternal.thumbnail"},
                        {"userContextId": 4294967295, "public": False, "name": "userContextIdInternal.webextStorageLocal"},
                    ],
                }
            ),
            encoding="utf-8",
        )
        (zp / "zen-sessions.jsonlz4").write_bytes(
            compress_mozlz4_literals(
                json.dumps({"spaces": [{"uuid": "u1", "name": "Home", "containerTabId": 0}, {"uuid": "u2", "name": "Corp", "containerTabId": 2}]}).encode("utf-8")
            )
        )

    def test_01_end_to_end_ardia_grade_migration_and_rollback(self) -> None:
        rep = mod.run_cookie_migration(
            arc_path=str(self.arc_root),
            zen_path=str(self.zen_root),
            skip_tracker_domains=True,
            dry_run=False,
            explicit_passphrase=self.passphrase,
        )
        self.assertEqual(rep.zen_schema_version, 16)
        totals = rep.summary_totals()
        self.assertEqual(totals["added"], 5)
        self.assertEqual(totals["skipped_domain_filter"], 1)  # doubleclick.net skipped!
        self.assertEqual(totals["skipped_invalid"], 1)        # ambiguous row
        self.assertEqual(totals["decrypt_failed"], 1)         # tampered v24 hash
        self.assertEqual(totals["skipped_expired"], 1)

        self.assertEqual(len(rep.created_containers), 1)
        self.assertEqual(rep.created_containers[0].user_context_id, 6)

        conn = sqlite3.connect(str(self.zen_prof_dir / "cookies.sqlite"))
        rows = {
            (oa, host, name): (val, exp, ss, part, ctime)
            for oa, host, name, val, exp, ss, part, ctime in conn.execute(
                "SELECT originAttributes, host, name, value, expiry, sameSite, isPartitionedAttributeSet, creationTime FROM moz_cookies"
            ).fetchall()
        }
        conn.close()

        self.assertEqual(rows[("", ".github.com", "user_session")][0], "gh_personal")
        self.assertEqual(rows[("", ".github.com", "user_session")][2], 256)
        self.assertEqual(rows[("^userContextId=2", ".github.com", "user_session")][0], "gh_work")
        self.assertEqual(rows[("^userContextId=6", ".linear.app", "session_token")][0], "lin_lab")
        self.assertEqual(rows[("", "gist.github.com", "empty_c")][0], "")
        self.assertEqual(rows[("^partitionKey=%28https%2Cyoutube.com%29", ".google.com", "NID_P")][0], "yt_part")

        zp_info = mod.discover_zen_profiles(str(self.zen_root))[0]
        mod.rollback_zen_backup(zp_info)
        self.assertFalse((self.zen_prof_dir / "cookies.sqlite").exists())

    def test_02_visual_site_picker_catalog_and_gui_http_endpoints(self) -> None:
        server, token = mod.create_gui_http_server(
            arc_path=str(self.arc_root),
            zen_path=str(self.zen_root),
            port=0,
        )
        port = server.server_address[1]
        th = threading.Thread(target=server.serve_forever, daemon=True)
        th.start()
        try:
            # 1. GET / serves Visual Site Picker HTML
            with urllib.request.urlopen(f"http://127.0.0.1:{port}/", timeout=3) as resp:
                html_text = resp.read().decode("utf-8")
                self.assertIn("可视化站点筛选", html_text)
                self.assertIn("/api/sites", html_text)

            # 2. POST /api/sites without CSRF token -> 403
            bad_req = urllib.request.Request(
                f"http://127.0.0.1:{port}/api/sites",
                data=b"{}",
                headers={"Content-Type": "application/json"},
                method="POST",
            )
            with self.assertRaises(urllib.error.HTTPError) as ctx:
                urllib.request.urlopen(bad_req, timeout=3)
            self.assertEqual(ctx.exception.code, 403)

            # 3. POST /api/sites with CSRF token returns full site catalog without Keychain!
            ok_req = urllib.request.Request(
                f"http://127.0.0.1:{port}/api/sites",
                data=b"{}",
                headers={"Content-Type": "application/json", "X-Arc2Zen-Token": token},
                method="POST",
            )
            with urllib.request.urlopen(ok_req, timeout=3) as resp:
                sites_data = json.loads(resp.read().decode("utf-8"))["sites"]

            by_dom = {s["base_domain"]: s for s in sites_data}
            self.assertIn("github.com", by_dom)
            self.assertIn("linear.app", by_dom)
            self.assertIn("doubleclick.net", by_dom)
            self.assertTrue(by_dom["github.com"]["has_auth_signal"])
            self.assertIn("user_session", by_dom["github.com"]["auth_cookie_names"])
            self.assertIn("gist.github.com", by_dom["github.com"]["hosts"])
            self.assertTrue(by_dom["doubleclick.net"]["is_tracker_domain"])

            # 4. Selective site migration: ONLY select ["linear.app"] -> only linear.app is imported!
            sel_rep = mod.run_cookie_migration(
                arc_path=str(self.arc_root),
                zen_path=str(self.zen_root),
                selected_base_domains=["linear.app"],
                dry_run=False,
                explicit_passphrase=self.passphrase,
            )
            self.assertEqual(sel_rep.summary_totals()["added"], 1)
            conn = sqlite3.connect(str(self.zen_prof_dir / "cookies.sqlite"))
            hosts_in_zen = [r[0] for r in conn.execute("SELECT host FROM moz_cookies").fetchall()]
            conn.close()
            self.assertEqual(hosts_in_zen, [".linear.app"])

            # 5. Empty site selection MUST raise empty_site_selection instead of importing all
            with self.assertRaises(mod.MigrationError) as m_err:
                mod.run_cookie_migration(
                    arc_path=str(self.arc_root),
                    zen_path=str(self.zen_root),
                    selected_base_domains=[],
                    dry_run=True,
                    explicit_passphrase=self.passphrase,
                )
            self.assertEqual(m_err.exception.code, "empty_site_selection")
        finally:
            server.shutdown()
            server.server_close()

    def test_03_v130_local_storage_leveldb_lsng_and_google_cohort_atomic_replace(self) -> None:
        def _enc_varint(n: int) -> bytes:
            out = bytearray()
            while True:
                b = n & 0x7F
                n >>= 7
                if n:
                    out.append(b | 0x80)
                else:
                    out.append(b)
                    return bytes(out)

        def _enc_dom_str(s: str) -> bytes:
            try:
                return b"\x01" + s.encode("latin-1")
            except UnicodeEncodeError:
                return b"\x00" + s.encode("utf-16-le", errors="surrogatepass")

        # 1. Seed Arc Default Local Storage/leveldb WAL (.log) with Telegram Web (0 HTTP cookies!) & Discord
        ls_dir = self.arc_root / "User Data" / "Default" / "Local Storage" / "leveldb"
        ls_dir.mkdir(parents=True, exist_ok=True)
        wal_ops = [
            (b"_https://web.telegram.org\x00" + _enc_dom_str("user_auth"), _enc_dom_str('{"dcID":2,"id":"777"}')),
            (b"_https://web.telegram.org\x00" + _enc_dom_str("dc2_auth_key"), _enc_dom_str('"' + "cd" * 64 + '"')),
            (b"_https://web.telegram.org\x00" + _enc_dom_str("account1"), _enc_dom_str('{"userId":"777","note":"中文"}')),
            (b"_https://discord.com\x00" + _enc_dom_str("token"), _enc_dom_str('"discord_live_token"')),
            (b"_https://discord.com\x00" + _enc_dom_str("MultiAccountStore"), _enc_dom_str('{"_state":{"users":[1]}}')),
            (b"_https://discord.com\x00" + _enc_dom_str("lone_surrogate"), _enc_dom_str("lz_\ud83d_raw")),
            (b"_https://frame.discord.com/^0https://blog.example\x00\x01skip_part", b"\x01ignored"),
        ]
        batch = bytearray(struct.pack("<QI", 100, len(wal_ops)))
        for uk, vl in wal_ops:
            batch.append(1)
            batch.extend(_enc_varint(len(uk)) + uk + _enc_varint(len(vl)) + vl)
        (ls_dir / "000004.log").write_bytes(struct.pack("<IHB", 0, len(batch), 1) + bytes(batch))

        # 2. Seed Arc Default Cookies with Google cohort: old master SID/LSID/OSID (Monday) + fresh 1PSIDTS/SIDCC (Friday)
        now = time.time()
        t_mon = self._chromium_ts(now - 5 * 86400)
        t_wed_us = int((now - 2 * 86400) * 1_000_000)
        t_fri = self._chromium_ts(now - 300)
        t_exp = self._chromium_ts(now + 90 * 86400)
        arc_def_db = self.arc_root / "User Data" / "Default" / "Network" / "Cookies"
        ac = sqlite3.connect(str(arc_def_db))
        for idx, (hk, nm, val, sec, httpo, upd) in enumerate([
            (".google.com", "SID", "arc_SID_ok", 0, 0, t_mon),
            ("accounts.google.com", "LSID", "arc_LSID_ok", 1, 1, t_mon),
            ("gemini.google.com", "OSID", "arc_GEMINI_OSID_ok", 1, 1, t_mon),
            (".google.com", "__Secure-1PSIDTS", "arc_1PSIDTS_fresh", 1, 1, t_fri),
        ], 50):
            ac.execute(
                "INSERT INTO cookies VALUES (?,?,?,?,?,?,?,?,?,?,?,1,1,1,-1,2,443,?)",
                (t_mon + idx, hk, "", nm, "", encrypt_chromium_v10(self.passphrase, hk, val), "/", t_exp, sec, httpo, upd, upd),
            )
        ac.commit()
        ac.close()

        # 3. Pre-populate Zen with Wednesday's signed-out Google cookies + stale Discord LSNG + storage.sqlite
        zc = sqlite3.connect(str(self.zen_prof_dir / "cookies.sqlite"))
        mod._ensure_moz_cookies_initialized(zc)
        for idx, (nm, val, hk) in enumerate([
            ("SID", "zen_signed_out_SID", ".google.com"),
            ("LSID", "zen_signed_out_LSID", "accounts.google.com"),
            ("OSID", "zen_signed_out_OSID", "gemini.google.com"),
            ("STALE_POISON", "remove_me", "accounts.google.com"),
        ], 1):
            zc.execute(
                """INSERT INTO moz_cookies (originAttributes, name, value, host, path, expiry, lastAccessed, creationTime, isSecure, isHttpOnly, sameSite, schemeMap, isPartitionedAttributeSet, updateTime)
                   VALUES ('', ?, ?, ?, '/', ?, ?, ?, 1, 1, 256, 2, 0, ?)""",
                (nm, val, hk, int((now + 86400) * 1000), t_wed_us, t_wed_us + idx, t_wed_us),
            )
        zc.commit()
        zc.close()

        stc = sqlite3.connect(str(self.zen_prof_dir / "storage.sqlite"))
        stc.execute("CREATE TABLE cache(valid INTEGER NOT NULL DEFAULT 0, build_id TEXT NOT NULL DEFAULT '')")
        stc.execute("INSERT INTO cache VALUES (1, '20261218')")
        stc.commit()
        stc.close()

        dc_dir = self.zen_prof_dir / "storage" / "default" / "https+++discord.com"
        (dc_dir / "ls").mkdir(parents=True, exist_ok=True)
        (dc_dir / ".metadata-v2").write_bytes(
            mod.build_gecko_metadata_v2(timestamp_us=t_wed_us, suffix="", group="discord.com", full_origin="https://discord.com")
        )
        dcls = sqlite3.connect(str(dc_dir / "ls" / "data.sqlite"))
        mod._ensure_gecko_lsng_db_initialized(dcls, "https://discord.com", t_wed_us)
        dcls.execute("INSERT INTO data VALUES ('StaleGuestKey', 5, 1, 0, 0, ?)", (b"guest",))
        dcls.commit()
        dcls.close()

        # 4. Verify Anti-Slop HTML (no emojis) & site catalog detects pure-LS telegram.org
        srv, tok = mod.create_gui_http_server(arc_path=str(self.arc_root), zen_path=str(self.zen_root), port=0)
        th = threading.Thread(target=srv.serve_forever, daemon=True)
        th.start()
        try:
            port = srv.server_address[1]
            html_doc = urllib.request.urlopen(f"http://127.0.0.1:{port}/", timeout=3).read().decode("utf-8")
            for emoji_ch in ("🔑", "⚡", "🆕", "🔄", "🚫", "🔍"):
                self.assertNotIn(emoji_ch, html_doc)
            s_req = urllib.request.Request(
                f"http://127.0.0.1:{port}/api/sites",
                data=b"{}",
                headers={"Content-Type": "application/json", "X-Arc2Zen-Token": tok},
                method="POST",
            )
            by_bd = {s["base_domain"]: s for s in json.loads(urllib.request.urlopen(s_req, timeout=3).read().decode("utf-8"))["sites"]}
            self.assertIn("telegram.org", by_bd)
            self.assertEqual(by_bd["telegram.org"]["ls_key_count"], 3)
            self.assertTrue(by_bd["telegram.org"]["has_auth_signal"])
            self.assertNotIn("blog.example", by_bd)
        finally:
            srv.shutdown()
            srv.server_close()

        # 5. Run migration with Site-Cohort Newer & Local Storage enabled!
        rep = mod.run_cookie_migration(
            arc_path=str(self.arc_root),
            zen_path=str(self.zen_root),
            selected_base_domains=["google.com", "telegram.org", "discord.com"],
            conflict_policy="newer",
            include_local_storage=True,
            dry_run=False,
            explicit_passphrase=self.passphrase,
        )
        tots = rep.summary_totals()
        self.assertEqual(tots["purged_stale"], 1)
        self.assertEqual(tots["ls_origins_written"], 2)

        zc2 = sqlite3.connect(str(self.zen_prof_dir / "cookies.sqlite"))
        g_map = {(r[0], r[1]): r[2] for r in zc2.execute("SELECT host, name, value FROM moz_cookies").fetchall()}
        zc2.close()
        self.assertEqual(g_map[(".google.com", "SID")], "arc_SID_ok")
        self.assertEqual(g_map[("accounts.google.com", "LSID")], "arc_LSID_ok")
        self.assertEqual(g_map[("gemini.google.com", "OSID")], "arc_GEMINI_OSID_ok")
        self.assertNotIn(("accounts.google.com", "STALE_POISON"), g_map)

        dcls2 = sqlite3.connect(str(dc_dir / "ls" / "data.sqlite"))
        dc_map = {r[0]: (r[1], bytes(r[2])) for r in dcls2.execute("SELECT key, conversion_type, value FROM data").fetchall()}
        dcls2.close()
        self.assertNotIn("StaleGuestKey", dc_map)
        self.assertEqual(dc_map["token"][1].decode("utf-8"), '"discord_live_token"')
        self.assertEqual(dc_map["lone_surrogate"][0], 0)

        # 6. Verify rollback restores Discord LS & removes newly created Telegram LS
        zp_info = mod.discover_zen_profiles(str(self.zen_root))[0]
        mod.rollback_zen_backup(zp_info)
        self.assertFalse((self.zen_prof_dir / "storage" / "default" / "https+++web.telegram.org").exists())

    def test_04_v140_waf_strip_firebase_idb_telegram_backfill_and_sso_cohorts(self) -> None:
        now_sec = time.time()
        exp_chr = self._chromium_ts(now_sec + 86400 * 30)
        ts_chr = self._chromium_ts(now_sec - 120)

        # 1. Seed Arc Cookies with ChatGPT + OpenAI (SSO companion) + transient WAF cookies + CF_Authorization
        def _mk_row(host: str, name: str, val: str, offset: int) -> tuple:
            t = ts_chr + offset
            return (
                t, host, "", name, "",
                encrypt_chromium_v10(self.passphrase, host, val),
                "/", exp_chr, 1, 1, t, 1, 1, 2, t,
            )

        arc_db_path = self.arc_root / "User Data" / "Default" / "Network" / "Cookies"
        for old_db in (arc_db_path, Path(str(arc_db_path) + "-wal"), Path(str(arc_db_path) + "-shm")):
            if old_db.exists():
                old_db.unlink()
        self._create_arc_db(
            arc_db_path,
            [
                _mk_row(".chatgpt.com", "__Secure-next-auth.session-token", "cgpt_sess_ok", 1),
                _mk_row(".chatgpt.com", "CF_Authorization", "cf_zt_jwt_keep", 2),
                _mk_row(".chatgpt.com", "cf_clearance", "waf_drop_1", 3),
                _mk_row(".chatgpt.com", "__cf_bm", "waf_drop_2", 4),
                _mk_row(".chatgpt.com", "cf_chl_rc_ni", "1", 5),
                _mk_row(".openai.com", "oai-did", "device_trust_keep", 6),
                _mk_row(".openai.com", "unified_session_manifest", "sso_manifest_keep", 7),
                _mk_row(".openai.com", "_cfuvid", "waf_drop_3", 8),
            ],
        )

        # 2. Seed Arc Local Storage for web.telegram.org with kz_version="Z" & WebK account1 ONLY
        def _make_ldb_log(recs: list[tuple[bytes, bytes]]) -> bytes:
            pl = bytearray(struct.pack("<QI", 1, len(recs)))
            for k, v in recs:
                pl.append(1)
                pl.extend(mod._encode_varint(len(k)))
                pl.extend(k)
                pl.extend(mod._encode_varint(len(v)))
                pl.extend(v)
            return struct.pack("<IHB", 0, len(pl), 1) + bytes(pl)

        ls_dir = self.arc_root / "User Data" / "Default" / "Local Storage" / "leveldb"
        ls_dir.mkdir(parents=True, exist_ok=True)
        for old_f in ls_dir.glob("*"):
            if old_f.is_file():
                old_f.unlink()
        (ls_dir / "CURRENT").write_text("MANIFEST-000001\n", encoding="utf-8")
        (ls_dir / "MANIFEST-000001").write_bytes(struct.pack("<IHB", 0, 2, 1) + bytes([0x02, 0x03]))
        acc1_str = json.dumps({"dcId": 4, "userId": "77889900", "dc4_auth_key": "aa" * 256, "dc4_server_salt": "bb" * 4})
        (ls_dir / "000003.log").write_bytes(
            _make_ldb_log([
                (b"VERSION", b"1"),
                (b"_https://web.telegram.org\x00\x01kz_version", b'\x01"Z"'),
                (b"_https://web.telegram.org\x00\x01account1", b"\x01" + acc1_str.encode("utf-8")),
            ])
        )

        # 3. Seed Arc IndexedDB LevelDB for https://www.ampere.sh (`firebaseLocalStorageDb`)
        def _u16be_len(s: str) -> bytes:
            raw = s.encode("utf-16-be")
            return mod._encode_varint(len(raw) // 2) + raw

        def _v8_s(s: str) -> bytes:
            raw = s.encode("latin-1")
            return b'"' + mod._encode_varint(len(raw)) + raw

        idb_dir = self.arc_root / "User Data" / "Default" / "IndexedDB" / "https_www.ampere.sh_0.indexeddb.leveldb"
        idb_dir.mkdir(parents=True, exist_ok=True)
        (idb_dir / "CURRENT").write_text("MANIFEST-000001\n", encoding="utf-8")
        (idb_dir / "MANIFEST-000001").write_bytes(struct.pack("<IHB", 0, 2, 1) + bytes([0x02, 0x03]))
        fb_k = "firebase:authUser:AIzaSyUnitTest:[DEFAULT]"
        v8_val = (
            bytes.fromhex("26ff15fe000000000000000000000000ff0f")
            + b"o" + _v8_s("fbase_key") + _v8_s(fb_k)
            + _v8_s("value") + b"o" + _v8_s("uid") + _v8_s("u_123")
            + _v8_s("stsTokenManager") + b"o" + _v8_s("refreshToken") + _v8_s("rt_secret_999")
            + b"{\x01{\x02{\x02"
        )
        (idb_dir / "000003.log").write_bytes(
            _make_ldb_log([
                (b"\x00\x00\x00\x00\xc9" + _u16be_len("https_www.ampere.sh_0@1") + _u16be_len("firebaseLocalStorageDb"), b"\x03"),
                (b"\x00\x03\x00\x00\x32\x01\x00", "firebaseLocalStorage".encode("utf-16-be")),
                (b"\x00\x03\x01\x01\x01" + _u16be_len(fb_k), v8_val),
            ])
        )

        # 4. Seed Zen with stale cf_clearance on .linux.do and stale Telegram tt-data IDB
        zconn = sqlite3.connect(str(self.zen_prof_dir / "cookies.sqlite"))
        mod._ensure_moz_cookies_initialized(zconn)
        zconn.execute(
            "INSERT OR REPLACE INTO moz_cookies (originAttributes, name, value, host, path, expiry, lastAccessed, creationTime, isSecure, isHttpOnly, sameSite, schemeMap, updateTime) VALUES ('', 'cf_clearance', 'stale_waf', '.linux.do', '/', ?, 50, 50, 1, 1, 256, 2, 50)",
            (int((now_sec + 3600) * 1000),),
        )
        zconn.execute(
            "INSERT OR REPLACE INTO moz_cookies (originAttributes, name, value, host, path, expiry, lastAccessed, creationTime, isSecure, isHttpOnly, sameSite, schemeMap, updateTime) VALUES ('', '_t', 'linuxdo_keep', 'linux.do', '/', ?, 51, 51, 1, 1, 256, 2, 51)",
            (int((now_sec + 3600) * 1000),),
        )
        zconn.commit()
        zconn.close()

        stale_tg_idb = self.zen_prof_dir / "storage" / "default" / "https+++web.telegram.org" / "idb"
        stale_tg_idb.mkdir(parents=True, exist_ok=True)
        (stale_tg_idb / "12345tt-data.sqlite").write_bytes(b"stale")

        # 5. Run catalog scan & migration (selecting chatgpt.com without openai.com to verify SSO auto-link!)
        arc_profs = mod.discover_arc_profiles(self.arc_root)
        zen_profs = mod.discover_zen_profiles(str(self.zen_root))
        cat = {e.base_domain: e for e in mod.scan_site_catalog(arc_profs, zen_profs[0])}
        self.assertTrue(cat["ampere.sh"].has_auth_signal)
        self.assertEqual(cat["ampere.sh"].idb_auth_keys, ["firebase:authUser"])
        self.assertEqual(cat["chatgpt.com"].sso_linked_domains, ["openai.com"])

        rep = mod.run_cookie_migration(
            arc_path=str(self.arc_root),
            zen_path=str(self.zen_root),
            arc_profile_filters=["Default"],
            selected_base_domains=["chatgpt.com", "telegram.org", "ampere.sh", "linux.do"],
            include_session=True,
            explicit_passphrase=self.passphrase,
        )
        tots = rep.summary_totals()
        self.assertEqual(tots["skipped_waf"], 4)
        self.assertEqual(tots["purged_waf"], 1)
        self.assertEqual(tots["idb_origins_written"], 1)
        self.assertEqual(tots["telegram_idb_cleaned"], 1)

        zconn2 = sqlite3.connect(str(self.zen_prof_dir / "cookies.sqlite"))
        zm = {(r[0], r[1]): r[2] for r in zconn2.execute("SELECT host, name, value FROM moz_cookies").fetchall()}
        zconn2.close()
        self.assertEqual(zm[(".chatgpt.com", "__Secure-next-auth.session-token")], "cgpt_sess_ok")
        self.assertEqual(zm[(".chatgpt.com", "CF_Authorization")], "cf_zt_jwt_keep")
        self.assertEqual(zm[(".openai.com", "oai-did")], "device_trust_keep")
        self.assertEqual(zm[("linux.do", "_t")], "linuxdo_keep")
        self.assertNotIn((".chatgpt.com", "cf_clearance"), zm)
        self.assertNotIn((".linux.do", "cf_clearance"), zm)

        # Verify Telegram backfill & stale IDB deletion
        self.assertFalse((stale_tg_idb / "12345tt-data.sqlite").exists())
        tgls = sqlite3.connect(str(self.zen_prof_dir / "storage" / "default" / "https+++web.telegram.org" / "ls" / "data.sqlite"))
        tg_rows = {r[0]: r[1].decode("utf-8") for r in tgls.execute("SELECT key, value FROM data").fetchall()}
        tgls.close()
        self.assertEqual(json.loads(tg_rows["user_auth"]), {"dcID": 4, "id": "77889900"})

        # Verify Gecko IndexedDB for ampere.sh
        fb_sq = self.zen_prof_dir / "storage" / "default" / "https+++www.ampere.sh" / "idb" / mod.gecko_idb_sqlite_filename("firebaseLocalStorageDb")
        self.assertTrue(fb_sq.is_file())
        fb_conn = sqlite3.connect(str(fb_sq))
        od = fb_conn.execute("SELECT key, data FROM object_data").fetchone()
        fb_conn.close()
        self.assertEqual(od[0], mod.encode_gecko_idb_key(fb_k))
        sc_raw = mod.snappy_decompress(od[1])
        self.assertEqual(struct.unpack_from("<II", sc_raw, 0), (0x00090003, 0xFFF10000))
        self.assertIn(b"rt_secret_999", sc_raw)

        # Rollback restores everything cleanly
        mod.rollback_zen_backup(zen_profs[0])
        self.assertTrue((stale_tg_idb / "12345tt-data.sqlite").is_file())
        self.assertFalse(fb_sq.exists())



    def test_05_v200_multi_browser_chrome_to_firefox_viewport_css_and_shim(self) -> None:
        import re
        import arc2zen_cookies as shim_mod

        self.assertEqual(mod.TOOL_VERSION, "0.2.21")
        self.assertEqual(shim_mod.TOOL_VERSION, "0.2.21")
        self.assertEqual(mod.CHROMIUM_SPECS_BY_ID["chrome"].keychain_services, (("Chrome Safe Storage", "Chrome"),))
        self.assertEqual(mod.GECKO_SPECS_BY_ID["firefox"].display_name, "Mozilla Firefox")

        chrome_ud = self.root / "Google" / "Chrome" / "User Data"
        ff_root = self.root / "Mozilla" / "Firefox"
        ff_prof = ff_root / "Profiles" / "f999.default-release"
        ff_prof.mkdir(parents=True)
        (ff_root / "profiles.ini").write_text(
            "[Profile0]\nName=default-release\nIsRelative=1\nPath=Profiles/f999.default-release\nDefault=1\n",
            encoding="utf-8",
        )

        now = time.time()
        c_ts = self._chromium_ts(now - 60)
        fut = self._chromium_ts(now + 86400 * 15)
        self._create_arc_db(
            chrome_ud / "Default" / "Network" / "Cookies",
            [
                (c_ts, ".github.com", "", "user_session", "", encrypt_chromium_v10(self.passphrase, ".github.com", "chrome_to_ff_ok"), "/", fut, 1, 1, c_ts, 1, 1, 2, c_ts),
                (c_ts + 1, ".github.com", "", "cf_clearance", "", encrypt_chromium_v10(self.passphrase, ".github.com", "waf_skip"), "/", fut, 1, 1, c_ts, 1, 1, 2, c_ts),
            ],
        )

        src_spec, resolved_src = mod.resolve_source_browser(chrome_ud)
        tgt_spec, ff_profs = mod.resolve_target_browser_profiles(ff_root)
        self.assertEqual(src_spec.browser_id, "chrome")
        self.assertEqual(tgt_spec.browser_id, "firefox")
        self.assertEqual(len(ff_profs), 1)

        rep = shim_mod.run_cookie_migration(
            arc_path=str(resolved_src),
            zen_path=str(ff_root),
            explicit_passphrase=self.passphrase,
        )
        self.assertEqual(rep.summary_totals()["added"], 1)
        self.assertEqual(rep.summary_totals()["skipped_waf"], 1)

        # Verify GUI zero-bottom-whitespace viewport CSS & multi-browser API
        server, csrf = mod.create_gui_http_server(arc_path=str(resolved_src), zen_path=str(ff_root), port=0)
        th = threading.Thread(target=server.serve_forever, daemon=True)
        th.start()
        try:
            url = f"http://127.0.0.1:{server.server_address[1]}"
            with urllib.request.urlopen(url + "/", timeout=5) as r:
                html = r.read().decode("utf-8")
            self.assertEqual(re.findall(r"[\U0001F300-\U0001FAFF\u2600-\u27BF]", html), [])
            self.assertNotIn("max-height: 520px", html)
            self.assertIn("max-height: none", html)
            self.assertIn("browser-sessions", html)
            self.assertIn("v0.2.21", html)
            self.assertIn('href="/favicon.svg"', html)
            self.assertIn('href="/favicon.ico"', html)
            self.assertIn('href="/apple-touch-icon.png"', html)
            with urllib.request.urlopen(url + "/favicon.svg", timeout=5) as rf_svg:
                svg_bytes = rf_svg.read()
                self.assertIn("image/svg+xml", rf_svg.headers.get("Content-Type", ""))
                self.assertIn(b"<svg", svg_bytes)
                self.assertIn(b'viewBox="0 0 128 128"', svg_bytes)
                self.assertIn(b"blu_fv", svg_bytes)
                self.assertIn(b"ck_fv", svg_bytes)
                self.assertIn(b"vio_fv", svg_bytes)
            with urllib.request.urlopen(url + "/favicon.ico", timeout=5) as rf_ico:
                ico_bytes = rf_ico.read()
                self.assertIn("image/x-icon", rf_ico.headers.get("Content-Type", ""))
                self.assertEqual(ico_bytes[:6], b"\x00\x00\x01\x00\x02\x00")
                self.assertIn(b"\x89PNG\r\n\x1a\n", ico_bytes)
            with urllib.request.urlopen(url + "/apple-touch-icon.png", timeout=5) as rf_png:
                png_bytes = rf_png.read()
                self.assertIn("image/png", rf_png.headers.get("Content-Type", ""))
                self.assertTrue(png_bytes.startswith(b"\x89PNG\r\n\x1a\n"))
            head_req = urllib.request.Request(url + "/favicon.ico", method="HEAD")
            with urllib.request.urlopen(head_req, timeout=5) as rf_head:
                self.assertEqual(rf_head.status, 200)
                self.assertEqual(rf_head.read(), b"")
            self.assertIn("自动重启目标浏览器", html)
            self.assertIn("拓展与配置", html)
            self.assertIn('data-ext-tab="disabled"', html)
            self.assertIn('data-ext-preset="all_mig"', html)
            self.assertIn('id="openTargetBtn"', html)
            self.assertIn("/api/decode_bundle", html)
            self.assertIn("[hidden] { display: none !important; }", html)
            self.assertIn("class=\"browser-route-cluster\"", html)
            self.assertIn("class=\"signal-cell\"", html)
            self.assertLess(html.index('id="sourceBrowser"'), html.index('id="swapBrowsersBtn"'))
            self.assertLess(html.index('id="swapBrowsersBtn"'), html.index('id="targetBrowser"'))
            self.assertGreater(html.index('id="sourceBrowser"'), html.index('</header>'))

            req = urllib.request.Request(
                url + "/api/scan",
                data=b"{}",
                headers={"Content-Type": "application/json", "X-C2F-Token": csrf},
                method="POST",
            )
            with urllib.request.urlopen(req, timeout=5) as sr:
                scan = json.loads(sr.read().decode("utf-8"))
            self.assertEqual(scan["selected_source_name"], "Google Chrome")
            self.assertEqual(scan["selected_target_name"], "Mozilla Firefox")
        finally:
            server.shutdown()
            server.server_close()



    def test_06_v010_four_way_helium_to_egolite_gecko_to_gecko_and_bundle(self) -> None:
        import chromium2firefox_sessions as c2f_shim

        self.assertEqual(mod.TOOL_VERSION, "0.2.21")
        self.assertEqual(c2f_shim.TOOL_VERSION, "0.2.21")
        self.assertEqual(mod._normalize_browser_id_alias("ego(lite)"), "ego-lite")
        self.assertEqual(mod.CHROMIUM_SPECS_BY_ID["helium"].keychain_services[0], ("Helium Storage Key", "Helium"))
        self.assertEqual(mod.CHROMIUM_SPECS_BY_ID["ego-lite"].keychain_services[0], ("ego safe storage", "ego"))

        now_us = int(time.time() * 1_000_000)
        exp_us = now_us + 86400 * 30 * 1_000_000

        # 1. Seed Helium (Chromium) with Network/Cookies + Local Storage (with lone surrogate) + Firebase IDB
        helium_root = self.root / "net.imput.helium"
        helium_def = helium_root / "Default"
        (helium_def / "Network").mkdir(parents=True)
        helium_pw = "helium-storage-key-secret"
        with mod.EphemeralArcKeyVault(helium_root, explicit_passphrase=helium_pw) as hv:
            enc_gh = mod.encrypt_chromium_cookie_value(hv, ".github.com", "helium_gh_sess", db_version=24)
            enc_empty = mod.encrypt_chromium_cookie_value(hv, ".github.com", "", db_version=24)
            enc_waf = mod.encrypt_chromium_cookie_value(hv, ".github.com", "waf_drop", db_version=24)
            self.assertEqual(len(enc_empty), 51)

        hconn = sqlite3.connect(str(helium_def / "Network" / "Cookies"))
        mod._ensure_chromium_cookies_initialized(hconn)
        c_chr = now_us + mod.CHROMIUM_EPOCH_OFFSET_US - 10_000_000
        e_chr = exp_us + mod.CHROMIUM_EPOCH_OFFSET_US
        hconn.execute("INSERT INTO cookies VALUES (?,?,?,?,?,?,?,?,?,?,?,1,1,1,1,2,443,?,2,0)", (c_chr, ".github.com", "", "user_session", "", enc_gh, "/", e_chr, 1, 1, c_chr, c_chr))
        hconn.execute("INSERT INTO cookies VALUES (?,?,?,?,?,?,?,?,?,?,?,1,1,1,1,2,443,?,2,0)", (c_chr + 1, ".github.com", "", "empty_flag", "", enc_empty, "/", e_chr, 1, 0, c_chr, c_chr))
        hconn.execute("INSERT INTO cookies VALUES (?,?,?,?,?,?,?,?,?,?,?,1,1,1,1,2,443,?,2,0)", (c_chr + 2, ".github.com", "", "cf_clearance", "", enc_waf, "/", e_chr, 1, 1, c_chr, c_chr))
        hconn.commit()
        hconn.close()

        h_prof = mod.discover_arc_profiles(helium_root)[0]
        lone_str = "discord_tok_\ud83d_lone"
        st_seed = mod.ProfileImportStats("Default", "Default", 0, "Default")
        mod.apply_local_storage_to_chromium(
            h_prof,
            [([("https://discord.com", {"token": '"live_dc_tok"', "surr": lone_str}, now_us)], st_seed)],
            now_us=now_us,
        )
        fb_obj = {
            "fbase_key": "firebase:authUser:AIzaSyHelium:[DEFAULT]",
            "value": {"uid": "u_helium_1", "displayName": "Alice", "stsTokenManager": {"refreshToken": "rt_hel_777"}},
        }
        mod.apply_firebase_idb_to_chromium(
            h_prof,
            [([("https://www.ampere.sh", {fb_obj["fbase_key"]: fb_obj}, now_us, None)], st_seed)],
            now_us=now_us,
        )

        # 2. Chromium -> Chromium: Helium -> ego lite (Default/Cookies direct layout + distinct Keychain password)
        ego_root = self.root / "Citro Labs" / "ego lite"
        ego_def = ego_root / "Default"
        ego_def.mkdir(parents=True)
        (ego_def / "Preferences").write_text('{"profile":{"name":"Person 1"}}', encoding="utf-8")
        econn = sqlite3.connect(str(ego_def / "Cookies"))
        mod._ensure_chromium_cookies_initialized(econn)
        econn.commit()
        econn.close()
        ego_pw = "ego-safe-storage-secret"

        with self.assertRaises(mod.MigrationError) as same_err:
            mod.run_universal_session_migration(source_selector=str(helium_root), target_selector=str(helium_root), explicit_passphrase=helium_pw)
        self.assertEqual(same_err.exception.code, "same_profile")

        rep_c2c = mod.run_universal_session_migration(
            source_selector=str(helium_root),
            target_selector=str(ego_root),
            explicit_passphrase=helium_pw,
            target_explicit_passphrase=ego_pw,
        )
        self.assertEqual(rep_c2c.summary_totals()["added"], 2)
        self.assertEqual(rep_c2c.summary_totals()["skipped_waf"], 1)
        self.assertEqual(rep_c2c.summary_totals()["ls_origins_written"], 1)
        self.assertEqual(rep_c2c.summary_totals()["idb_origins_written"], 1)

        ego_prof = mod.discover_arc_profiles(ego_root)[0]
        self.assertEqual(ego_prof.cookies_db_path, ego_def / "Cookies")
        with mod.EphemeralArcKeyVault(ego_root, explicit_passphrase=ego_pw) as ev:
            cks_ego, _ = mod.read_and_convert_arc_profile_cookies(
                ego_prof, mod.ProfileMapping("Default", "Person 1", [], 0, "Default", "check"), ev, now_us=now_us
            )
        self.assertEqual({c.name: c.value for c in cks_ego}, {"user_session": "helium_gh_sess", "empty_flag": ""})
        ego_ls, _ = mod.read_arc_profile_local_storage(ego_def, use_cache=False)
        self.assertEqual(ego_ls["https://discord.com"]["surr"], lone_str)

        # 3. Chromium (ego lite) -> Gecko (Firefox) -> Gecko (Zen) -> Chromium (Brave)
        ff_root = self.root / "FirefoxTmp"
        (ff_root / "Profiles" / "ff1.default-release").mkdir(parents=True)
        (ff_root / "profiles.ini").write_text("[Profile0]\nName=default-release\nIsRelative=1\nPath=Profiles/ff1.default-release\nDefault=1\n", encoding="utf-8")
        rep_c2g = mod.run_universal_session_migration(source_selector=str(ego_root), target_selector=str(ff_root), explicit_passphrase=ego_pw)
        self.assertEqual(rep_c2g.summary_totals()["added"], 2)

        zen2_root = self.root / "ZenTmp"
        (zen2_root / "Profiles" / "z1.Default").mkdir(parents=True)
        (zen2_root / "profiles.ini").write_text("[Profile0]\nName=Default\nIsRelative=1\nPath=Profiles/z1.Default\nDefault=1\n", encoding="utf-8")
        rep_g2g = mod.run_universal_session_migration(source_selector=str(ff_root), target_selector=str(zen2_root))
        self.assertEqual(rep_g2g.summary_totals()["added"], 2)
        self.assertEqual(rep_g2g.summary_totals()["ls_origins_written"], 1)
        self.assertEqual(rep_g2g.summary_totals()["idb_origins_written"], 1)

        brave_root = self.root / "BraveSoftware" / "Brave-Browser"
        (brave_root / "Default").mkdir(parents=True)
        (brave_root / "Default" / "Preferences").write_text('{"profile":{"name":"Brave Main"}}', encoding="utf-8")
        rep_g2c = mod.run_universal_session_migration(source_selector=str(zen2_root), target_selector=str(brave_root), target_explicit_passphrase="brave-pw")
        self.assertEqual(rep_g2c.summary_totals()["added"], 2)
        self.assertEqual(rep_g2c.summary_totals()["idb_origins_written"], 1)

        # 4. Portable bundle export/import + Chromium SHA-256 rollback
        b_dict = mod.export_sessions_to_bundle_dict(source_selector=str(zen2_root))
        b_file = self.root / "portable.psb"
        mod.write_session_bundle_file(b_file, b_dict, passphrase="bundle-pass")
        self.assertTrue(b_file.read_bytes().startswith(b"PSBE1\x00"))
        loaded_b = mod.deserialize_session_bundle_bytes(b_file.read_bytes(), passphrase="bundle-pass")
        self.assertEqual(loaded_b["profiles"][0]["local_storage"]["https://discord.com"]["surr"], lone_str)

        mod.rollback_any_target(str(ego_root))
        ec2 = sqlite3.connect(str(ego_def / "Cookies"))
        self.assertEqual(ec2.execute("SELECT COUNT(*) FROM cookies").fetchone()[0], 0)
        ec2.close()

    def test_07_v012_auto_relaunch_lifecycle_import_rollback_and_psb_decode(self) -> None:
        import base64
        import os
        import signal

        spawned_procs: list[subprocess.Popen] = []
        pid_registry = self.root / "spawned_pids.txt"

        def _cleanup_pids() -> None:
            for proc_item in spawned_procs:
                try:
                    proc_item.kill()
                except OSError:
                    pass
                try:
                    proc_item.wait(timeout=2)
                except Exception:
                    pass
            if pid_registry.is_file():
                for line in pid_registry.read_text(encoding="utf-8").splitlines():
                    if line.strip().isdigit():
                        try:
                            os.kill(int(line.strip()), signal.SIGKILL)
                        except OSError:
                            pass

        self.addCleanup(_cleanup_pids)

        # 1. Nested macOS .app helper extraction & isolated temp-root safety guard
        fake_outer_app = self.root / "FakeZen.app"
        nested_helper = fake_outer_app / "Contents" / "MacOS" / "plugin-container.app" / "Contents" / "MacOS" / "plugin-container"
        nested_helper.parent.mkdir(parents=True)
        nested_helper.write_text("", encoding="utf-8")
        self.assertEqual(mod._extract_outermost_macos_app_bundle(str(nested_helper)), fake_outer_app)
        self.assertIsNone(
            mod.resolve_browser_launch_target(
                "chromium",
                "ego-lite",
                launch_hint=None,
                target_path=self.root / "Citro Labs" / "ego lite",
            )
        )

        # 2. Chromium target: live dummy PID SingletonLock -> graceful quit -> SQLite commit -> auto relaunch -> rollback auto relaunch
        chr_tgt = self.root / "CustomChrTarget"
        chr_def = chr_tgt / "Default"
        (chr_def / "Network").mkdir(parents=True)
        (chr_def / "Preferences").write_text('{"profile":{"name":"TargetMain"}}', encoding="utf-8")
        tconn = sqlite3.connect(str(chr_def / "Network" / "Cookies"))
        mod._ensure_chromium_cookies_initialized(tconn)
        tconn.commit()
        tconn.close()

        relaunch_events = self.root / "chr_relaunch_events.txt"
        chr_launcher = self.root / "relaunch_chr.sh"
        chr_launcher.write_text(
            "#!/bin/sh\n"
            f'/usr/bin/python3 -c \'import sqlite3,sys; c=sqlite3.connect({json.dumps(str(chr_def / "Network" / "Cookies"))}); '
            f'cnt=c.execute("SELECT COUNT(*) FROM cookies").fetchone()[0]; c.close(); '
            f'arg=sys.argv[1] if len(sys.argv)>1 else ""; '
            f'open({json.dumps(str(relaunch_events))}, "a").write(str(cnt)+("|"+arg if arg else "")+"\\n")\' "$@"\n'
            "/bin/sleep 30 >/dev/null 2>&1 &\n"
            "NEW_PID=$!\n"
            f'echo "$NEW_PID" >> {json.dumps(str(pid_registry))}\n'
            f'ln -sf "testhost-$NEW_PID" {json.dumps(str(chr_tgt / "SingletonLock"))}\n',
            encoding="utf-8",
        )
        chr_launcher.chmod(0o755)

        p1 = subprocess.Popen(["/bin/sleep", "30"])
        spawned_procs.append(p1)
        os.symlink(f"testhost-{p1.pid}", chr_tgt / "SingletonLock")
        self.assertTrue(mod.is_chromium_running(chr_tgt))

        rep_imp = mod.run_universal_session_migration(
            source_selector=str(self.arc_root),
            target_selector=str(chr_tgt),
            source_profile_filters=["Default"],
            domain_filters=["github.com"],
            quit_target=True,
            relaunch_target=True,
            target_launch_hint=str(chr_launcher),
            target_reopen_url="http://127.0.0.1:18924/?job=test123",
            explicit_passphrase=self.passphrase,
            target_explicit_passphrase="target-chr-pass",
        )
        def _wait_true(pred, timeout: float = 8.0) -> bool:
            dl = time.monotonic() + timeout
            while time.monotonic() < dl:
                if pred():
                    return True
                time.sleep(0.05)
            return bool(pred())

        p1.wait(timeout=3)
        self.assertTrue(rep_imp.target_was_running)
        self.assertTrue(rep_imp.target_relaunched)
        self.assertTrue(_wait_true(lambda: mod.is_chromium_running(chr_tgt)))
        events_after_imp = relaunch_events.read_text(encoding="utf-8").splitlines()
        self.assertEqual(events_after_imp, ["2|http://127.0.0.1:18924/?job=test123"])

        restored_bk, rb_relaunched = mod.rollback_any_target_with_status(
            str(chr_tgt),
            quit_target=True,
            relaunch_target=True,
            target_launch_hint=str(chr_launcher),
        )
        self.assertTrue(restored_bk.is_dir())
        self.assertTrue(rb_relaunched)
        self.assertTrue(_wait_true(lambda: mod.is_chromium_running(chr_tgt)))
        events_after_rb = relaunch_events.read_text(encoding="utf-8").splitlines()
        self.assertEqual(events_after_rb, ["2|http://127.0.0.1:18924/?job=test123", "0"])

        # 3. Gecko target: premature-quit guard when source passphrase fails BEFORE writing + auto-relaunch on valid import
        g_proc = subprocess.Popen(["/bin/sleep", "30"])
        spawned_procs.append(g_proc)
        os.symlink(f"127.0.0.1:+{g_proc.pid}", self.zen_prof_dir / "lock")
        self.assertTrue(mod.is_zen_running(self.zen_prof_dir))

        g_events = self.root / "gecko_relaunch_events.txt"
        g_launcher = self.root / "relaunch_gecko.sh"
        g_launcher.write_text(
            "#!/bin/sh\n"
            f'echo "gecko_up" >> {json.dumps(str(g_events))}\n'
            "/bin/sleep 30 >/dev/null 2>&1 &\n"
            "GPID=$!\n"
            f'echo "$GPID" >> {json.dumps(str(pid_registry))}\n'
            f'ln -sf "127.0.0.1:+$GPID" {json.dumps(str(self.zen_prof_dir / "lock"))}\n',
            encoding="utf-8",
        )
        g_launcher.chmod(0o755)

        # If source has zero matching domains or empty selection error before write, running Gecko must NOT be killed!
        with self.assertRaises(mod.MigrationError):
            mod.run_cookie_migration(
                arc_path=str(self.arc_root),
                zen_path=str(self.zen_root),
                selected_base_domains=[],
                quit_zen=True,
                target_launch_hint=str(g_launcher),
                explicit_passphrase=self.passphrase,
            )
        self.assertIsNone(g_proc.poll())
        self.assertTrue(mod.is_zen_running(self.zen_prof_dir))

        rep_g = mod.run_cookie_migration(
            arc_path=str(self.arc_root),
            zen_path=str(self.zen_root),
            domain_filters=["linear.app"],
            quit_zen=True,
            relaunch_target=True,
            target_launch_hint=str(g_launcher),
            explicit_passphrase=self.passphrase,
        )
        g_proc.wait(timeout=3)
        self.assertTrue(rep_g.target_was_running)
        self.assertTrue(rep_g.target_relaunched)
        self.assertTrue(_wait_true(lambda: mod.is_zen_running(self.zen_prof_dir)))
        self.assertEqual(g_events.read_text(encoding="utf-8").splitlines(), ["gecko_up"])

        # 4. Live HTTP /api/decode_bundle for encrypted PSBE1\x00 .psb with lone surrogate + /api/open_target
        lone_val = "tok_\ud83d_surr"
        psb_bytes = mod.serialize_session_bundle_bytes(
            {
                "format": "browser-sessions-bundle",
                "version": 1,
                "tool_version": mod.TOOL_VERSION,
                "exported_at": "2026-12-19T00:00:00Z",
                "source": {"engine": "chromium", "browser_id": "helium", "browser_name": "Helium"},
                "profiles": [
                    {
                        "id": "Default",
                        "label": "Default",
                        "spaces": [],
                        "cookies": [],
                        "local_storage": {"https://discord.com": {"token": lone_val}},
                        "firebase_idb": {},
                    }
                ],
            },
            passphrase="psb-secret-key",
        )
        self.assertTrue(psb_bytes.startswith(b"PSBE1\x00"))

        server, csrf = mod.create_gui_http_server(arc_path=str(self.arc_root), zen_path=str(self.zen_root), port=0)
        th = threading.Thread(target=server.serve_forever, daemon=True)
        th.start()
        try:
            base_url = f"http://127.0.0.1:{server.server_address[1]}"
            dec_req = urllib.request.Request(
                base_url + "/api/decode_bundle",
                data=json.dumps({"raw_b64": base64.b64encode(psb_bytes).decode("ascii"), "passphrase": "psb-secret-key"}).encode("utf-8"),
                headers={"Content-Type": "application/json", "X-C2F-Token": csrf},
                method="POST",
            )
            with urllib.request.urlopen(dec_req, timeout=5) as dr:
                dec_payload = json.loads(dr.read().decode("utf-8"))
            self.assertEqual(dec_payload["bundle"]["format"], "browser-sessions-bundle")

            # Feed decoded bundle directly into /api/sites to verify end-to-end lone surrogate roundtrip
            sites_req = urllib.request.Request(
                base_url + "/api/sites",
                data=json.dumps({"bundle_data": dec_payload["bundle"], "arc_profiles": ["Default"]}).encode("utf-8"),
                headers={"Content-Type": "application/json", "X-C2F-Token": csrf},
                method="POST",
            )
            with urllib.request.urlopen(sites_req, timeout=5) as sr:
                sites_payload = json.loads(sr.read().decode("utf-8"))
            self.assertEqual(sites_payload["sites"][0]["base_domain"], "discord.com")

            # Verify /?job=... query route returns HTTP 200 HTML and /api/job_status returns clean not_found
            with urllib.request.urlopen(base_url + "/?job=nonexistent", timeout=5) as jr:
                self.assertEqual(jr.status, 200)
                self.assertIn("(当前浏览器)", jr.read().decode("utf-8"))
            j_req = urllib.request.Request(
                base_url + "/api/job_status",
                data=json.dumps({"job_id": "nonexistent"}).encode("utf-8"),
                headers={"Content-Type": "application/json", "X-C2F-Token": csrf},
                method="POST",
            )
            with urllib.request.urlopen(j_req, timeout=5) as jsr:
                self.assertEqual(json.loads(jsr.read().decode("utf-8"))["status"], "not_found")
        finally:
            server.shutdown()
            server.server_close()

        # 5. Current-browser auto-detection (nested macOS Helpers + HTTP headers + unpinned GUI server)
        self.assertEqual(
            mod._identify_browser_id_from_exec_or_app(
                "/Applications/Helium.app/Contents/Frameworks/Helium Framework.framework/Versions/159/Helpers/Helium Helper (Aperitif).app/Contents/MacOS/Helium Helper (Aperitif)"
            ),
            "helium",
        )
        self.assertEqual(
            mod._identify_browser_id_from_exec_or_app(
                "/Applications/ego lite.app/Contents/Frameworks/ego Framework.framework/Helpers/ego Helper (Aperitif Renderer).app/Contents/MacOS/ego Helper (Aperitif Renderer)"
            ),
            "ego-lite",
        )
        self.assertEqual(
            mod._identify_browser_id_from_exec_or_app(
                "/Applications/Firefox Nightly.app/Contents/MacOS/plugin-container.app/Contents/MacOS/plugin-container"
            ),
            "firefox-nightly",
        )
        self.assertEqual(
            mod._identify_browser_id_from_exec_or_app(
                "/Applications/Firefox.app/Contents/MacOS/plugin-container.app/Contents/MacOS/plugin-container"
            ),
            "firefox",
        )
        self.assertEqual(
            mod._identify_browser_id_from_exec_or_app("/Applications/Zen.app/Contents/MacOS/zen"),
            "zen",
        )
        self.assertEqual(
            mod._detect_http_request_browser_id(
                ("192.0.2.1", 0),
                {"User-Agent": "Mozilla/5.0 Gecko/20100101 Firefox/147.0", "Sec-CH-UA": ""},
                {"arc", "helium", "firefox", "zen"},
            ),
            "firefox",
        )
        self.assertEqual(
            mod._detect_http_request_browser_id(
                ("192.0.2.1", 0),
                {"User-Agent": "Mozilla/5.0 Chrome/147.0.0.0", "Sec-CH-UA": '"Chromium";v="147"', "X-Browser-Hint": "Chromium,Brave"},
                {"arc", "brave", "chrome", "zen"},
            ),
            "brave",
        )
        self.assertIn("Library/Application Support/app.zen-browser.zen", mod.GECKO_SPECS_BY_ID["zen"].darwin_rels)

        # 6. v0.1.4 Viewer-as-Default-Target + Rich-Source Ranking + Active Profile + Collision Preservation
        now_us_14 = int(time.time() * 1_000_000)
        exp_us = now_us_14 + 86400 * 30 * 1_000_000
        c_chr = now_us_14 + mod.CHROMIUM_EPOCH_OFFSET_US
        fake_home = self.root / "v014_fake_home"
        ego_empty = fake_home / "Library" / "Application Support" / "ego(lite)" / "Default" / "Network"
        ego_empty.mkdir(parents=True)
        ec = sqlite3.connect(str(ego_empty / "Cookies"))
        mod._ensure_chromium_cookies_initialized(ec)
        ec.commit()
        ec.close()

        hel_ud = fake_home / "Library" / "Application Support" / "net.imput.helium"
        (hel_ud / "Default" / "Network").mkdir(parents=True)
        (hel_ud / "Profile 1" / "Network").mkdir(parents=True)
        (hel_ud / "Local State").write_text(
            json.dumps({"profile": {"last_used": "Profile 1", "info_cache": {"Default": {"name": "P0"}, "Profile 1": {"name": "Work"}}}}),
            encoding="utf-8",
        )
        hc0 = sqlite3.connect(str(hel_ud / "Default" / "Network" / "Cookies"))
        mod._ensure_chromium_cookies_initialized(hc0)
        hc0.commit()
        hc0.close()
        hc1 = sqlite3.connect(str(hel_ud / "Profile 1" / "Network" / "Cookies"))
        mod._ensure_chromium_cookies_initialized(hc1)
        for idx_c in range(30):
            hc1.execute(
                "INSERT INTO cookies VALUES (?,?,?,?,?,?,?,?,1,1,?,1,1,1,1,2,443,?,2,0)",
                (c_chr + idx_c, f".site{idx_c}.example", "", "sid", f"v{idx_c}", b"", "/", exp_us + mod.CHROMIUM_EPOCH_OFFSET_US, c_chr, c_chr),
            )
        hc1.commit()
        hc1.close()

        zen_home = fake_home / "Library" / "Application Support" / "zen"
        zp1 = zen_home / "Profiles" / "p1.default"
        zp2 = zen_home / "Profiles" / "p2.active"
        zp1.mkdir(parents=True)
        zp2.mkdir(parents=True)
        (zen_home / "profiles.ini").write_text(
            "[Profile0]\nName=OldDefault\nIsRelative=1\nPath=Profiles/p1.default\nDefault=1\n\n"
            "[Profile1]\nName=LiveWork\nIsRelative=1\nPath=Profiles/p2.active\n",
            encoding="utf-8",
        )
        os.symlink(f"127.0.0.1:+{os.getpid()}", str(zp2 / "lock"))

        crashed_pref = hel_ud / "Profile 1" / "Preferences"
        crashed_pref.write_text(json.dumps({"profile": {"exit_type": "Crashed", "exited_cleanly": False}}), encoding="utf-8")
        mod._mark_chromium_clean_exit(hel_ud)
        fixed_pref = json.loads(crashed_pref.read_text(encoding="utf-8"))
        self.assertEqual(fixed_pref["profile"]["exit_type"], "Normal")
        self.assertTrue(fixed_pref["profile"]["exited_cleanly"])

        hel_profs = mod.discover_arc_profiles(hel_ud)
        self.assertEqual(mod.select_chromium_profile(hel_profs, None).dir_name, "Profile 1")

        zen_profs_parsed = mod._parse_zen_root(zen_home)
        self.assertEqual(mod.select_zen_profile(zen_profs_parsed, None).name, "LiveWork")

        import unittest.mock
        with unittest.mock.patch.dict(os.environ, {"HOME": str(fake_home)}), \
             unittest.mock.patch.object(mod, "_snapshot_running_browser_ids", return_value={"ego-lite", "zen"}), \
             unittest.mock.patch.object(mod, "_detect_system_default_browser_id", return_value="zen"), \
             unittest.mock.patch.object(mod, "_detect_http_request_browser_id", return_value="zen"):
            srv_v14, tok_v14 = mod.create_gui_http_server(port=0)
            th_v14 = threading.Thread(target=srv_v14.serve_forever, daemon=True)
            th_v14.start()
            try:
                u14 = f"http://127.0.0.1:{srv_v14.server_address[1]}"
                r_scan = urllib.request.Request(
                    u14 + "/api/scan",
                    data=b"{}",
                    headers={"Content-Type": "application/json", "X-C2F-Token": tok_v14},
                    method="POST",
                )
                sc14 = json.loads(urllib.request.urlopen(r_scan, timeout=5).read().decode("utf-8"))
                self.assertEqual(sc14["viewer_browser_id"], "zen")
                self.assertEqual(sc14["selected_target_id"], "zen")
                self.assertEqual(sc14["selected_source_id"], "helium")
                self.assertTrue(sc14["selected_zen_path"].endswith("p2.active"))

                r_col = urllib.request.Request(
                    u14 + "/api/scan",
                    data=json.dumps({"source_browser": "helium", "target_browser": "helium"}).encode("utf-8"),
                    headers={"Content-Type": "application/json", "X-C2F-Token": tok_v14},
                    method="POST",
                )
                sc_col = json.loads(urllib.request.urlopen(r_col, timeout=5).read().decode("utf-8"))
                self.assertEqual(sc_col["selected_target_id"], "helium")
                self.assertNotEqual(sc_col["selected_source_id"], "helium")
            finally:
                srv_v14.shutdown()
                srv_v14.server_close()

    def test_08_v015_gui_js_syntax_dom_integrity_and_server_resilience(self) -> None:
        import html.parser
        import re
        import subprocess
        import urllib.error

        rendered = mod.GUI_TEMPLATE.replace("__CSRF_TOKEN__", json.dumps("tok-test")).replace("__TOOL_VERSION__", mod.TOOL_VERSION)
        self.assertNotIn("__CSRF_TOKEN__", rendered)
        self.assertNotIn("__TOOL_VERSION__", rendered)
        leftover_tokens = [t for t in re.findall(r"__[A-Z][A-Z0-9_]+__", rendered) if t != "__ARC2ZEN_PREVIEW_DATA__"]
        self.assertEqual(leftover_tokens, [])

        class _IdCollector(html.parser.HTMLParser):
            def __init__(self) -> None:
                super().__init__()
                self.ids = set()

            def handle_starttag(self, tag: str, attrs) -> None:
                for k, v in attrs:
                    if k == "id" and v:
                        self.ids.add(v)

        idc = _IdCollector()
        idc.feed(rendered)
        scripts = re.findall(r"<script\b[^>]*>(.*?)</script>", rendered, flags=re.S | re.I)
        self.assertGreaterEqual(len(scripts), 2)

        all_js = "\n".join(scripts)
        ref_ids = set(re.findall(r'getElementById\(\s*["\']([^"\']+)["\']\s*\)', all_js))
        self.assertGreaterEqual(len(ref_ids), 50)
        self.assertEqual(ref_ids - idc.ids, set(), f"Missing HTML IDs referenced in JS: {sorted(ref_ids - idc.ids)}")

        jsc_bin = Path("/System/Library/Frameworks/JavaScriptCore.framework/Versions/Current/Helpers/jsc")
        if jsc_bin.is_file():
            for idx, sc in enumerate(scripts):
                chk = subprocess.run(
                    [str(jsc_bin), "-e", f"new Function({json.dumps(sc)});"],
                    capture_output=True,
                    text=True,
                    timeout=10,
                )
                self.assertEqual(chk.returncode, 0, f"JS SyntaxError in script block {idx}: {chk.stdout} {chk.stderr}")
            bad_js = 'const broken = "line1\nline2";'
            bad_probe = subprocess.run(
                [str(jsc_bin), "-e", f"new Function({json.dumps(bad_js)});"],
                capture_output=True,
                text=True,
                timeout=5,
            )
            self.assertNotEqual(bad_probe.returncode, 0)

        srv, tok = mod.create_gui_http_server(port=0)
        th = threading.Thread(target=srv.serve_forever, daemon=True)
        th.start()
        try:
            base_u = f"http://127.0.0.1:{srv.server_address[1]}"
            health = json.loads(urllib.request.urlopen(base_u + "/api/health", timeout=5).read().decode("utf-8"))
            self.assertTrue(health["ok"])
            self.assertEqual(health["app"], "browser-sessions")
            self.assertEqual(health["version"], mod.TOOL_VERSION)

            bad_req = urllib.request.Request(
                base_u + "/api/scan",
                data=b"{not-valid-json",
                headers={"Content-Type": "application/json", "X-C2F-Token": tok},
                method="POST",
            )
            with self.assertRaises(urllib.error.HTTPError) as ctx_err:
                urllib.request.urlopen(bad_req, timeout=5)
            self.assertEqual(ctx_err.exception.code, 400)
            err_payload = json.loads(ctx_err.exception.read().decode("utf-8"))
            self.assertEqual(err_payload["code"], "bad_json")
        finally:
            srv.shutdown()
            srv.server_close()

        mod._RUNNING_BROWSERS_CACHE = (time.monotonic(), {"zen"})
        mod.clear_runtime_caches(running_only=True)
        self.assertEqual(mod._RUNNING_BROWSERS_CACHE[0], 0.0)

    def test_09_v020_extensions_and_configs_four_way_bundle_and_rollback(self) -> None:
        import os
        import unittest.mock
        import zipfile

        # 1. Seed Chromium Default profile with Violentmonkey & Dark Reader extensions + LevelDB configs
        chr_prof = self.arc_root / "User Data" / "Default"
        vm_id = "jinjaccalgkegednnccohejagnlnfdag"
        dr_id = "eimadpbcbfnmbkopoojfekhnkhdbieeh"
        vm_gid = "{aecec67f-0d10-4fa7-b7c7-609a2db280cf}"
        dr_gid = "addon@darkreader.org"

        for cid, nm, ver in ((vm_id, "Violentmonkey", "2.21.0"), (dr_id, "Dark Reader", "4.9.96")):
            vdir = chr_prof / "Extensions" / cid / ver
            vdir.mkdir(parents=True, exist_ok=True)
            (vdir / "manifest.json").write_text(
                json.dumps({"manifest_version": 3, "name": nm, "version": ver, "permissions": ["storage"]}),
                encoding="utf-8",
            )

        (chr_prof / "Secure Preferences").write_text(
            json.dumps(
                {
                    "extensions": {
                        "settings": {
                            vm_id: {"state": 1, "location": 1, "path": f"{vm_id}/2.21.0"},
                            dr_id: {"state": 1, "location": 1, "path": f"{dr_id}/4.9.96"},
                        }
                    }
                }
            ),
            encoding="utf-8",
        )

        vm_local_cfg = {
            "scripts": [{"id": 1, "meta": {"name": "GG++", "namespace": "https://linux.do"}}],
            "code:1": "// ==UserScript==\n// @name GG++\n// ==/UserScript==\nconsole.log('ok');",
            "options": {"autoUpdate": 1, "editorTheme": "tomorrow-night"},
        }
        vm_sync_cfg = {"syncEnabled": True, "cloudProvider": "webdav"}
        dr_local_cfg = {
            "schemeVersion": 2,
            "enabled": True,
            "theme": {"mode": 1, "brightness": 100, "contrast": 95},
            "uiOrigin": f"chrome-extension://{dr_id}/ui/popup.html",
        }
        mod._write_chromium_json_leveldb_dir(chr_prof / "Local Extension Settings" / vm_id, vm_local_cfg, conflict_policy="overwrite")
        mod._write_chromium_json_leveldb_dir(chr_prof / "Sync Extension Settings" / vm_id, vm_sync_cfg, conflict_policy="overwrite")
        mod._write_chromium_json_leveldb_dir(chr_prof / "Local Extension Settings" / dr_id, dr_local_cfg, conflict_policy="overwrite")

        # Also test Stylus IndexedDB -> storage.local cross-engine bridge helper
        sty_sample = [{"id": 7, "name": "Dark GitHub", "enabled": True, "sections": [{"code": "body{background:#111}"}]}]
        sty_target_local = {}
        bridged_cnt = mod._bridge_stylus_styles_into_storage_local(sty_target_local, sty_sample)
        self.assertEqual(bridged_cnt, 1)
        self.assertTrue(sty_target_local["dbInChromeStorage"])
        self.assertEqual(sty_target_local["style-7"]["name"], "Dark GitHub")

        def _fake_amo_lookup(*, slug_or_guid=None, search_name=None, homepage_url="", crx_id=None):
            key = str(slug_or_guid or search_name or "").lower()
            if "violentmonkey" in key or "aecec67f" in key:
                return {"guid": vm_gid, "slug": "violentmonkey", "version": "2.21.0", "url": "https://amo.test/vm.xpi", "hash": ""}
            if "dark" in key:
                return {"guid": dr_gid, "slug": "darkreader", "version": "4.9.96", "url": "https://amo.test/dr.xpi", "hash": ""}
            return None

        def _fake_amo_download(amo_meta, dest_xpi: Path) -> bool:
            dest_xpi.parent.mkdir(parents=True, exist_ok=True)
            gid = amo_meta["guid"]
            with zipfile.ZipFile(dest_xpi, "w", compression=zipfile.ZIP_DEFLATED) as zf:
                zf.writestr(
                    "manifest.json",
                    json.dumps(
                        {
                            "manifest_version": 2,
                            "name": "Simulated Signed XPI",
                            "version": amo_meta.get("version") or "1.0",
                            "browser_specific_settings": {"gecko": {"id": gid}},
                        }
                    ),
                )
            return True

        # Verify _get_local_peer_extension_index unpacks real discovery tuples without error
        with unittest.mock.patch.dict(os.environ, {"HOME": str(self.root)}):
            mod._LOCAL_PEER_EXT_INDEX_CACHE = (0.0, {})
            real_peer_idx = mod._get_local_peer_extension_index()
            self.assertIn("gecko_by_id", real_peer_idx)
            self.assertIn("crx_by_id", real_peer_idx)
            mod._LOCAL_PEER_EXT_INDEX_CACHE = (0.0, {})

        empty_peer_idx = {
            "gecko_by_id": {}, "gecko_by_name": {}, "gecko_by_hp": {},
            "crx_by_id": {}, "crx_by_name": {}, "crx_by_hp": {},
        }
        with unittest.mock.patch.object(mod, "_get_local_peer_extension_index", return_value=empty_peer_idx), \
             unittest.mock.patch.object(mod, "_lookup_amo_addon", side_effect=_fake_amo_lookup), \
             unittest.mock.patch.object(mod, "_download_verified_amo_xpi", side_effect=_fake_amo_download):

            # 2. Verify GUI /api/extensions endpoint discovers both extensions and counts accurately
            srv, tok = mod.create_gui_http_server(arc_path=str(self.arc_root), zen_path=str(self.zen_root), port=0)
            th = threading.Thread(target=srv.serve_forever, daemon=True)
            th.start()
            try:
                base_u = f"http://127.0.0.1:{srv.server_address[1]}"
                ereq = urllib.request.Request(
                    base_u + "/api/extensions",
                    data=b"{}",
                    headers={"Content-Type": "application/json", "X-C2F-Token": tok},
                    method="POST",
                )
                eres = json.loads(urllib.request.urlopen(ereq, timeout=5).read().decode("utf-8"))
                by_id = {e["source_id"]: e for e in eres["extensions"]}
                self.assertIn(vm_id, by_id)
                self.assertIn(dr_id, by_id)
                self.assertEqual(by_id[vm_id]["storage_local_count"], 3)
                self.assertEqual(by_id[vm_id]["storage_sync_count"], 2)
                self.assertEqual(by_id[vm_id]["target_id"], vm_gid)
                self.assertTrue(by_id[vm_id]["can_migrate"])
            finally:
                srv.shutdown()
                srv.server_close()

            # 3. Execute extensions-only Chromium -> Gecko migration (`selected_base_domains=[]`, `include_extensions=True`)
            rep_c2g = mod.run_universal_session_migration(
                source_selector=str(self.arc_root),
                target_selector=str(self.zen_root),
                selected_base_domains=[],
                include_cookies=False,
                include_local_storage=False,
                include_extensions=True,
                selected_extension_ids=[vm_id, dr_id],
                install_missing_extensions=True,
                dry_run=False,
            )
            tots_c2g = rep_c2g.summary_totals()
            self.assertEqual(tots_c2g["extensions_installed"], 2)
            self.assertEqual(tots_c2g["ext_storage_keys_written"], 9)

            self.assertTrue((self.zen_prof_dir / "extensions" / f"{vm_gid}.xpi").is_file())
            self.assertTrue((self.zen_prof_dir / "extensions" / f"{dr_gid}.xpi").is_file())
            prefs_txt = (self.zen_prof_dir / "prefs.js").read_text(encoding="utf-8")
            self.assertIn("extensions.webextensions.uuids", prefs_txt)
            self.assertIn(f"extensions.webextensions.ExtensionStorageIDB.migrated.{vm_gid}", prefs_txt)

            g_vm_cfg = mod.read_gecko_extension_config(self.zen_prof_dir, vm_gid)
            self.assertEqual(g_vm_cfg["storage_local"]["code:1"], vm_local_cfg["code:1"])
            self.assertEqual(g_vm_cfg["storage_local"]["options"]["editorTheme"], "tomorrow-night")
            self.assertEqual(g_vm_cfg["storage_sync"]["cloudProvider"], "webdav")

            g_dr_cfg = mod.read_gecko_extension_config(self.zen_prof_dir, dr_gid)
            self.assertTrue(g_dr_cfg["storage_local"]["uiOrigin"].startswith("moz-extension://"))
            self.assertTrue(g_dr_cfg["storage_local"]["uiOrigin"].endswith("/ui/popup.html"))

            # 4. Export Gecko extensions + configs to encrypted .psb bundle & verify round-trip decode
            b_dict = mod.export_sessions_to_bundle_dict(
                source_selector=str(self.zen_root),
                selected_base_domains=[],
                include_cookies=False,
                include_local_storage=False,
                include_extensions=True,
            )
            self.assertEqual(len(b_dict.get("extensions") or []), 2)
            psb_raw = mod.serialize_session_bundle_bytes(b_dict, passphrase="ext-bundle-secret")
            b_dec = mod.deserialize_session_bundle_bytes(psb_raw, passphrase="ext-bundle-secret")
            self.assertEqual(len(b_dec.get("extensions") or []), 2)

            # 5. Migrate Gecko -> Fresh Chromium target (`selected_base_domains=[]`, `include_extensions=True`)
            fresh_chr = self.root / "FreshHelium"
            (fresh_chr / "User Data" / "Default").mkdir(parents=True, exist_ok=True)
            (fresh_chr / "User Data" / "Default" / "Preferences").write_text("{}", encoding="utf-8")
            rep_g2c = mod.run_universal_session_migration(
                source_selector=str(self.zen_root),
                target_selector=str(fresh_chr),
                selected_base_domains=[],
                include_cookies=False,
                include_local_storage=False,
                include_extensions=True,
                install_missing_extensions=True,
                dry_run=False,
            )
            self.assertEqual(rep_g2c.summary_totals()["extensions_installed"], 2)
            self.assertTrue(bool(rep_g2c.pending_extension_guide))
            self.assertTrue(Path(rep_g2c.pending_extension_guide).is_file())
            ext_json_p = fresh_chr / "User Data" / "External Extensions" / f"{vm_id}.json"
            self.assertTrue(ext_json_p.is_file())

            c_vm_back = mod.read_chromium_extension_config(fresh_chr / "User Data" / "Default", vm_id)
            self.assertEqual(c_vm_back["storage_local"]["code:1"], vm_local_cfg["code:1"])
            self.assertEqual(c_vm_back["storage_sync"]["cloudProvider"], "webdav")
            c_dr_back = mod.read_chromium_extension_config(fresh_chr / "User Data" / "Default", dr_id)
            self.assertEqual(c_dr_back["storage_local"]["uiOrigin"], f"chrome-extension://{dr_id}/ui/popup.html")

            # 6. Verify atomic rollback on both Chromium and Gecko targets
            mod.rollback_chromium_backup(fresh_chr / "User Data" / "Default")
            self.assertFalse(ext_json_p.exists())
            self.assertFalse((fresh_chr / "User Data" / "Default" / "Local Extension Settings" / vm_id).exists())

            zp_info = mod.discover_zen_profiles(str(self.zen_root))[0]
            mod.rollback_zen_backup(zp_info)
            self.assertFalse((self.zen_prof_dir / "extensions" / f"{vm_gid}.xpi").exists())
            self.assertFalse((self.zen_prof_dir / "extensions" / f"{dr_gid}.xpi").exists())
            self.assertFalse((self.zen_prof_dir / "storage-sync-v2.sqlite").exists())

    def test_10_v021_mv3_unpacked_and_cws_gecko_transcode_amo_resilience_and_rollback(self) -> None:
        import unittest.mock
        import zipfile

        chr_prof = self.arc_root / "User Data" / "Default"
        # 1. Create an unpacked Chromium MV3 extension modeled on Registor (`service_worker`, `incognito: "split"`, `/icon-16.png`, `contentSettings`)
        unpacked_dir = self.root / "RegistorUnpacked"
        (unpacked_dir / "content-scripts").mkdir(parents=True, exist_ok=True)
        (unpacked_dir / "icon-16.png").write_bytes(b"\x89PNG\r\n\x1a\n")
        (unpacked_dir / "background.js").write_text(
            'const api = globalThis.browser?.runtime?.id ? globalThis.browser : globalThis.chrome;\nconsole.log(api);\n',
            encoding="utf-8",
        )
        (unpacked_dir / "content-scripts" / "main.js").write_text("console.log('world main');\n", encoding="utf-8")
        (unpacked_dir / "manifest.json").write_text(
            json.dumps(
                {
                    "manifest_version": 3,
                    "name": "Registor",
                    "version": "2026.12.8.1209",
                    "version_name": "2026-12-08",
                    "minimum_chrome_version": "120",
                    "incognito": "split",
                    "icons": {"16": "/icon-16.png"},
                    "action": {"default_title": "Open Registor", "default_icon": {"16": "/icon-16.png"}},
                    "permissions": ["storage", "cookies", "contentSettings", "scripting", "alarms"],
                    "background": {"service_worker": "/background.js"},
                    "content_scripts": [{"matches": ["https://example.com/*"], "js": ["/content-scripts/main.js"], "world": "MAIN"}],
                }
            ),
            encoding="utf-8",
        )

        # 2. Create a CWS-only MV3 popup extension (`Get Favicon`) + BilibiliSponsorBlock (`小电视空降助手`)
        reg_id = "fhphdhedaflphciacbkafpfdnpmpbhol"
        gf_id = "gpipahagclehninhhjkhbkliinfofnhe"
        bili_id = "eaoelafamejbnggahofapllmfhlhajdd"
        bili_gid = "{a5d2d894-e83a-4cee-b842-0a5f1cb85ee9}"

        gf_dir = chr_prof / "Extensions" / gf_id / "2.0_0"
        (gf_dir / "_metadata").mkdir(parents=True, exist_ok=True)
        (gf_dir / "_metadata" / "verified_contents.json").write_text("{}", encoding="utf-8")
        (gf_dir / "manifest.fingerprint").write_text("fp", encoding="utf-8")
        (gf_dir / "popup.html").write_text("<!doctype html><script src='popup.js'></script>", encoding="utf-8")
        (gf_dir / "popup.js").write_text("chrome.tabs.query({active:true,currentWindow:true},()=>{});", encoding="utf-8")
        (gf_dir / "manifest.json").write_text(
            json.dumps(
                {
                    "manifest_version": 3,
                    "name": "Get Favicon",
                    "version": "2.0",
                    "key": "MIIBIjANBgkqh",
                    "differential_fingerprint": "1.abc",
                    "update_url": "https://clients2.google.com/service/update2/crx",
                    "permissions": ["activeTab"],
                    "action": {"default_popup": "/popup.html"},
                }
            ),
            encoding="utf-8",
        )

        bili_dir = chr_prof / "Extensions" / bili_id / "0.18.0_0"
        bili_dir.mkdir(parents=True, exist_ok=True)
        (bili_dir / "manifest.json").write_text(
            json.dumps({"manifest_version": 3, "name": "小电视空降助手", "version": "0.18.0", "permissions": ["storage"]}),
            encoding="utf-8",
        )

        (chr_prof / "Secure Preferences").write_text(
            json.dumps(
                {
                    "extensions": {
                        "settings": {
                            reg_id: {"state": 1, "location": 4, "path": str(unpacked_dir)},
                            gf_id: {"state": 1, "location": 1, "path": f"{gf_id}/2.0_0"},
                            bili_id: {"state": 1, "location": 1, "path": f"{bili_id}/0.18.0_0"},
                        }
                    }
                }
            ),
            encoding="utf-8",
        )
        mod._write_chromium_json_leveldb_dir(
            chr_prof / "Local Extension Settings" / reg_id,
            {"step": "completed", "kagi_ref": "ok"},
            conflict_policy="overwrite",
        )
        mod._write_chromium_json_leveldb_dir(
            chr_prof / "Sync Extension Settings" / bili_id,
            {"skipCategories": ["sponsor", "selfpromo"]},
            conflict_policy="overwrite",
        )

        # Enable unsigned extensions in Zen prefs.js (`xpinstall.signatures.required = false`)
        (self.zen_prof_dir / "prefs.js").write_text('user_pref("xpinstall.signatures.required", false);\n', encoding="utf-8")

        # 3. Verify transient network error does NOT poison `_AMO_LOOKUP_CACHE`
        mod.clear_runtime_caches()
        with unittest.mock.patch("urllib.request.urlopen", side_effect=TimeoutError("transient amo timeout")):
            res_err = mod._lookup_amo_addon(search_name="小电视空降助手")
            self.assertIsNone(res_err)
        self.assertEqual(len(mod._AMO_LOOKUP_CACHE), 0)

        # 4. Migrate all 3 extensions (`小电视空降助手` via registry+AMO, `Registor` via MV3 unpacked transcode, `Get Favicon` via CWS MV3 repack fallback)
        def _fake_amo_lookup(*, slug_or_guid=None, search_name=None, homepage_url="", crx_id=None):
            if slug_or_guid in (bili_gid, "小电视空降助手") or search_name == "小电视空降助手":
                return {"guid": bili_gid, "slug": "小电视空降助手", "version": "0.18.0", "url": "https://amo.test/bili.xpi", "hash": ""}
            return None

        def _fake_amo_dl(amo_meta, dest_xpi: Path) -> bool:
            dest_xpi.parent.mkdir(parents=True, exist_ok=True)
            with zipfile.ZipFile(dest_xpi, "w") as zf:
                zf.writestr("manifest.json", json.dumps({"manifest_version": 3, "name": "小电视空降助手", "version": "0.18.0", "browser_specific_settings": {"gecko": {"id": bili_gid}}}))
            return True

        empty_peer = {"gecko_by_id": {}, "gecko_by_name": {}, "gecko_by_hp": {}, "crx_by_id": {}, "crx_by_name": {}, "crx_by_hp": {}}
        with unittest.mock.patch.object(mod, "_get_local_peer_extension_index", return_value=empty_peer), \
             unittest.mock.patch.object(mod, "_lookup_amo_addon", side_effect=_fake_amo_lookup), \
             unittest.mock.patch.object(mod, "_download_verified_amo_xpi", side_effect=_fake_amo_dl):
            rep = mod.run_universal_session_migration(
                source_selector=str(self.arc_root),
                target_selector=str(self.zen_root),
                selected_base_domains=[],
                include_cookies=False,
                include_local_storage=False,
                include_extensions=True,
                selected_extension_ids=[reg_id, gf_id, bili_id],
                install_missing_extensions=True,
                dry_run=False,
            )
            self.assertEqual(rep.summary_totals()["extensions_installed"], 3)

        # Verify transcoded Registor XPI manifest complies with Gecko MV3 rules
        reg_xpi = self.zen_prof_dir / "extensions" / "registor@migrated.local.xpi"
        gf_xpi = self.zen_prof_dir / "extensions" / "get-favicon@migrated.local.xpi"
        bili_xpi = self.zen_prof_dir / "extensions" / f"{bili_gid}.xpi"
        self.assertTrue(reg_xpi.is_file())
        self.assertTrue(gf_xpi.is_file())
        self.assertTrue(bili_xpi.is_file())

        with zipfile.ZipFile(reg_xpi, "r") as zf:
            rmf = json.loads(zf.read("manifest.json").decode("utf-8"))
            self.assertEqual(rmf["browser_specific_settings"]["gecko"]["id"], "registor@migrated.local")
            self.assertEqual(rmf["background"], {"scripts": ["background.js"]})
            self.assertNotIn("incognito", rmf)
            self.assertNotIn("minimum_chrome_version", rmf)
            self.assertNotIn("version_name", rmf)
            self.assertNotIn("contentSettings", rmf["permissions"])
            self.assertEqual(rmf["icons"]["16"], "icon-16.png")
            self.assertEqual(rmf["action"]["default_icon"]["16"], "icon-16.png")
            self.assertEqual(rmf["content_scripts"][0]["js"], ["content-scripts/main.js"])
            self.assertEqual(rmf["content_scripts"][0]["world"], "MAIN")

        with zipfile.ZipFile(gf_xpi, "r") as zf:
            self.assertNotIn("manifest.fingerprint", zf.namelist())
            self.assertFalse(any(n.startswith("_metadata/") for n in zf.namelist()))
            gmf = json.loads(zf.read("manifest.json").decode("utf-8"))
            self.assertNotIn("key", gmf)
            self.assertNotIn("differential_fingerprint", gmf)
            self.assertNotIn("update_url", gmf)
            self.assertEqual(gmf["action"]["default_popup"], "popup.html")

        # Verify configs persisted & rollback removes all 3 dynamically created XPIs and UUID storage dirs
        reg_cfg = mod.read_gecko_extension_config(self.zen_prof_dir, "registor@migrated.local")
        self.assertEqual(reg_cfg["storage_local"]["step"], "completed")
        bili_cfg = mod.read_gecko_extension_config(self.zen_prof_dir, bili_gid)
        self.assertEqual(bili_cfg["storage_sync"]["skipCategories"], ["sponsor", "selfpromo"])

        zp_info = mod.discover_zen_profiles(str(self.zen_root))[0]
        mod.rollback_zen_backup(zp_info)
        self.assertFalse(reg_xpi.exists())
        self.assertFalse(gf_xpi.exists())
        self.assertFalse(bili_xpi.exists())

    def test_11_v022_disabled_state_incognito_mv3_origins_pinning_and_collision_guard(self) -> None:
        import unittest.mock
        import zipfile

        # 1. Generic stem collision guard & AMO full-name priority
        self.assertEqual(mod._normalize_ext_match_name("AI Sidebar"), "")
        self.assertEqual(mod._normalize_ext_match_name("New Tab"), "")
        self.assertEqual(mod._normalize_ext_full_name("AI Sidebar"), "aisidebar")
        self.assertNotEqual(mod._normalize_ext_match_name("Violentmonkey"), "")

        fake_amo_search = {
            "results": [
                {
                    "guid": "wrong-popular@addon",
                    "slug": "ai-sidebar-chatgpt-pro",
                    "name": {"en-US": "AI Sidebar - ChatGPT Assistant"},
                    "homepage": {"en-US": "https://wrong.example.com"},
                    "current_version": {"version": "9.9", "file": {"url": "https://amo.test/wrong.xpi", "hash": ""}},
                },
                {
                    "guid": "exact-ai-sidebar@addon",
                    "slug": "ai-sidebar-exact",
                    "name": {"en-US": "AI Sidebar"},
                    "homepage": {"en-US": "https://exact.example.com"},
                    "current_version": {"version": "1.2", "file": {"url": "https://amo.test/exact.xpi", "hash": ""}},
                },
            ]
        }
        mod.clear_runtime_caches()
        with unittest.mock.patch.object(mod, "_fetch_amo_json", return_value=(fake_amo_search, False)):
            hit_exact = mod._lookup_amo_addon(search_name="AI Sidebar")
            self.assertIsNotNone(hit_exact)
            self.assertEqual(hit_exact["guid"], "exact-ai-sidebar@addon")

        fake_amo_only_partial = {"results": [fake_amo_search["results"][0]]}
        mod.clear_runtime_caches()
        with unittest.mock.patch.object(mod, "_fetch_amo_json", return_value=(fake_amo_only_partial, False)):
            self.assertIsNone(mod._lookup_amo_addon(search_name="AI Sidebar"))

        # 2. CWS MV3 repack safety guard + userScripts/DNR/_locales transcode checks
        oauth_dir = self.root / "cws_oauth_ext"
        oauth_dir.mkdir(parents=True, exist_ok=True)
        (oauth_dir / "manifest.json").write_text(
            json.dumps({"manifest_version": 3, "name": "OAuthOnly", "version": "1.0", "oauth2": {"client_id": "x", "scopes": []}}),
            encoding="utf-8",
        )
        self.assertFalse(mod._can_repack_chromium_ext_for_gecko(oauth_dir, is_unpacked=False))

        dnr_dir = self.root / "dnr_userscripts_ext"
        (dnr_dir / "_locales").mkdir(parents=True, exist_ok=True)  # empty _locales without messages.json
        (dnr_dir / "manifest.json").write_text(
            json.dumps({
                "manifest_version": 3,
                "name": "DnrUserScripts",
                "version": "1.0",
                "default_locale": "en",
                "permissions": ["storage", "userScripts", "declarativeNetRequest"],
                "declarative_net_request": {"rule_resources": [{"id": "r1", "enabled": True, "path": "/rules/r1.json"}]},
            }),
            encoding="utf-8",
        )
        trans_mf = mod._transcode_chromium_manifest_for_gecko(
            json.loads((dnr_dir / "manifest.json").read_text(encoding="utf-8")),
            "dnr-userscripts@migrated.local",
            src_dir=dnr_dir,
        )
        self.assertNotIn("userScripts", trans_mf["permissions"])
        self.assertIn("userScripts", trans_mf["optional_permissions"])
        self.assertEqual(trans_mf["declarative_net_request"]["rule_resources"][0]["path"], "rules/r1.json")
        self.assertNotIn("default_locale", trans_mf)

        # 3. Multi-profile Chromium source -> Gecko target:
        #    - Extension A (`Violentmonkey`): enabled in Default (pinned), disabled in Profile 1 (with extra keys) -> OR-merged as enabled + pinned!
        #    - Extension B (`StorageAce` CWS MV3): disabled (`disable_reasons: [1]`) + `incognito: true` + `host_permissions` -> newly sideloaded in Gecko as userDisabled=True, active=False, privateBrowsingAllowed, MV3 origins pre-granted!
        #    - Extension C (`ClearURLs`): disabled in Chromium, ALREADY installed & active in Zen with stale storage.local -> synced to userDisabled=True, active=False and stale storage.local cleared on overwrite!
        chr_p0 = self.arc_root / "User Data" / "Default"
        chr_p1 = self.arc_root / "User Data" / "Profile 1"
        chr_p1.mkdir(parents=True, exist_ok=True)
        (chr_p1 / "Network").mkdir(parents=True, exist_ok=True)

        vm_cid = "jinjaccalgkegednnccohejagnlnfdag"
        vm_gid = "{aecec67f-0d10-4fa7-b7c7-609a2db280cf}"
        sa_cid = "cpbgcbmddckpmhfbdckeolkkhkjjmplo"
        sa_gid = "storageace@migrated.local"
        cu_cid = "lckanjgmijmafbedllaakclkaicjfmnk"
        cu_gid = "{74145f27-f039-47ce-a470-a662b129930a}"

        for pdir in (chr_p0, chr_p1):
            v_d = pdir / "Extensions" / vm_cid / "2.31.0_0"
            v_d.mkdir(parents=True, exist_ok=True)
            (v_d / "manifest.json").write_text(
                json.dumps({"manifest_version": 3, "name": "Violentmonkey", "version": "2.31.0", "action": {"default_title": "VM"}, "host_permissions": ["<all_urls>"]}),
                encoding="utf-8",
            )

        sa_d = chr_p0 / "Extensions" / sa_cid / "1.5.0_0"
        sa_d.mkdir(parents=True, exist_ok=True)
        (sa_d / "popup.html").write_text("<!doctype html>", encoding="utf-8")
        (sa_d / "manifest.json").write_text(
            json.dumps({
                "manifest_version": 3,
                "name": "StorageAce",
                "version": "1.5.0",
                "permissions": ["storage", "cookies"],
                "host_permissions": ["https://*.github.com/*"],
                "content_scripts": [{"matches": ["https://app.example.org/*"], "js": ["cs.js"]}],
                "action": {"default_popup": "/popup.html"},
            }),
            encoding="utf-8",
        )
        (sa_d / "cs.js").write_text("console.log(1);", encoding="utf-8")

        cu_d = chr_p0 / "Extensions" / cu_cid / "1.27.3_0"
        cu_d.mkdir(parents=True, exist_ok=True)
        (cu_d / "manifest.json").write_text(
            json.dumps({"manifest_version": 2, "name": "ClearURLs", "version": "1.27.3", "permissions": ["storage"]}),
            encoding="utf-8",
        )

        (chr_p0 / "Preferences").write_text(
            json.dumps({"extensions": {"pinned_extensions": [vm_cid]}}),
            encoding="utf-8",
        )
        (chr_p0 / "Secure Preferences").write_text(
            json.dumps({
                "extensions": {
                    "settings": {
                        vm_cid: {"state": 1, "location": 1, "incognito": False},
                        sa_cid: {"location": 1, "disable_reasons": [1], "incognito": True},
                        cu_cid: {"state": 0, "location": 1, "disable_reasons": [1]},
                    }
                }
            }),
            encoding="utf-8",
        )
        # Profile 1 has Violentmonkey disabled, but more storage keys -> merged state must keep enabled=True & pinned=True!
        (chr_p1 / "Secure Preferences").write_text(
            json.dumps({"extensions": {"settings": {vm_cid: {"state": 0, "location": 1, "disable_reasons": [1]}}}}),
            encoding="utf-8",
        )
        mod._write_chromium_json_leveldb_dir(
            chr_p1 / "Local Extension Settings" / vm_cid,
            {"k1": 1, "k2": 2},
            conflict_policy="overwrite",
        )

        # Pre-populate Zen target with ClearURLs currently ACTIVE + stale storage.local + realistic uiCustomization state
        cu_uid = "11111111-2222-4333-8444-555555555555"
        cu_xpi = self.zen_prof_dir / "extensions" / f"{cu_gid}.xpi"
        cu_xpi.parent.mkdir(parents=True, exist_ok=True)
        with zipfile.ZipFile(cu_xpi, "w") as zf:
            zf.writestr("manifest.json", json.dumps({"manifest_version": 2, "name": "ClearURLs", "version": "1.27.3", "browser_specific_settings": {"gecko": {"id": cu_gid}}}))
        (self.zen_prof_dir / "extensions.json").write_text(
            json.dumps({
                "schemaVersion": 37,
                "addons": [
                    {
                        "id": cu_gid,
                        "location": "app-profile",
                        "type": "extension",
                        "version": "1.27.3",
                        "active": True,
                        "userDisabled": False,
                        "appDisabled": False,
                        "visible": True,
                        "seen": True,
                        "path": str(cu_xpi),
                        "defaultLocale": {"name": "ClearURLs"},
                    }
                ],
            }),
            encoding="utf-8",
        )
        ui_state_init = {
            "placements": {
                "nav-bar": ["back-button", "forward-button", "urlbar-container", "unified-extensions-button"],
                "unified-extensions-area": [f"{mod._gecko_make_widget_id(vm_gid)}-browser-action"],
            },
            "seen": [],
            "currentVersion": 20,
        }
        (self.zen_prof_dir / "prefs.js").write_text(
            'user_pref("xpinstall.signatures.required", false);\n'
            f'user_pref("extensions.webextensions.uuids", {json.dumps(json.dumps({cu_gid: cu_uid}))});\n'
            f'user_pref("browser.uiCustomization.state", {json.dumps(json.dumps(ui_state_init))});\n',
            encoding="utf-8",
        )
        zp_init = mod.discover_zen_profiles(str(self.zen_root))[0]
        mod._write_gecko_webext_storage_local_sqlite(
            zp_init, cu_uid, {"stale_rule": "must_be_cleared"}, conflict_policy="overwrite", now_us=int(time.time() * 1_000_000), idb_user_ver=2621448
        )
        self.assertEqual(mod.read_gecko_extension_config(self.zen_prof_dir, cu_gid, cu_uid)["storage_local"], {"stale_rule": "must_be_cleared"})

        def _fake_amo_lookup_v22(*, slug_or_guid=None, search_name=None, homepage_url="", crx_id=None):
            if slug_or_guid in (vm_gid, "violentmonkey") or search_name == "Violentmonkey":
                return {"guid": vm_gid, "slug": "violentmonkey", "version": "2.31.0", "url": "https://amo.test/vm.xpi", "hash": ""}
            return None

        def _fake_amo_dl_v22(amo_meta, dest_xpi: Path) -> bool:
            dest_xpi.parent.mkdir(parents=True, exist_ok=True)
            with zipfile.ZipFile(dest_xpi, "w") as zf:
                zf.writestr(
                    "manifest.json",
                    json.dumps({
                        "manifest_version": 3,
                        "name": "Violentmonkey",
                        "version": "2.31.0",
                        "action": {"default_title": "VM"},
                        "host_permissions": ["<all_urls>"],
                        "browser_specific_settings": {"gecko": {"id": vm_gid}},
                    }),
                )
            return True

        empty_peer = {"gecko_by_id": {}, "gecko_by_name": {}, "gecko_by_hp": {}, "crx_by_id": {}, "crx_by_name": {}, "crx_by_hp": {}}
        with unittest.mock.patch.object(mod, "_get_local_peer_extension_index", return_value=empty_peer), \
             unittest.mock.patch.object(mod, "_lookup_amo_addon", side_effect=_fake_amo_lookup_v22), \
             unittest.mock.patch.object(mod, "_download_verified_amo_xpi", side_effect=_fake_amo_dl_v22):
            rep22 = mod.run_universal_session_migration(
                source_selector=str(self.arc_root),
                target_selector=str(self.zen_root),
                selected_base_domains=[],
                include_cookies=False,
                include_local_storage=False,
                include_extensions=True,
                selected_extension_ids=[vm_cid, sa_cid, cu_cid],
                install_missing_extensions=True,
                conflict_policy="overwrite",
                dry_run=False,
            )
            self.assertEqual(rep22.summary_totals()["extensions_installed"], 2)
            self.assertEqual(rep22.summary_totals()["extensions_updated"], 1)

        # Verify Gecko extensions.json disabled preservation for BOTH newly sideloaded StorageAce AND pre-existing ClearURLs
        ej_after = json.loads((self.zen_prof_dir / "extensions.json").read_text(encoding="utf-8"))
        by_id_after = {a["id"]: a for a in ej_after["addons"]}
        self.assertIn(sa_gid, by_id_after)
        self.assertEqual(by_id_after[sa_gid]["location"], "app-profile")
        self.assertTrue(by_id_after[sa_gid]["userDisabled"])
        self.assertFalse(by_id_after[sa_gid]["active"])
        self.assertTrue(by_id_after[cu_gid]["userDisabled"])
        self.assertFalse(by_id_after[cu_gid]["active"])

        # Verify ClearURLs stale storage.local was wiped by empty source overwrite
        self.assertEqual(mod.read_gecko_extension_config(self.zen_prof_dir, cu_gid, cu_uid)["storage_local"], {})
        # Verify Violentmonkey multi-profile merged config + toolbar pinning in prefs.js
        self.assertEqual(mod.read_gecko_extension_config(self.zen_prof_dir, vm_gid)["storage_local"], {"k1": 1, "k2": 2})
        pinned_widgets_after = mod._read_gecko_pinned_widget_ids(self.zen_prof_dir)
        self.assertIn(f"{mod._gecko_make_widget_id(vm_gid)}-browser-action", pinned_widgets_after)

        # Verify extension-preferences.json: StorageAce has internal:privateBrowsingAllowed + MV3 origins; Violentmonkey has <all_urls>
        ep_after = mod._read_gecko_extension_preferences(self.zen_prof_dir)
        self.assertIn("internal:privateBrowsingAllowed", ep_after[sa_gid]["permissions"])
        self.assertIn("https://*.github.com/*", ep_after[sa_gid]["origins"])
        self.assertIn("https://app.example.org/*", ep_after[sa_gid]["origins"])
        self.assertIn("<all_urls>", ep_after[vm_gid]["origins"])
        self.assertIn("<all_urls>", ep_after[vm_gid]["permissions"])

        # 4. Reverse direction (Gecko -> MAC-protected Chromium target) + bundle roundtrip
        mac_chr = self.root / "MacProtectedChrome"
        mac_def = mac_chr / "User Data" / "Default"
        self._create_arc_db(mac_def / "Network" / "Cookies", [])
        (mac_def / "Preferences").write_text("{}", encoding="utf-8")
        sec_before_str = json.dumps(
            {"protection": {"macs": {"extensions": {"settings": {cu_cid: "HMAC_SIG"}}}}, "extensions": {"settings": {cu_cid: {"state": 1, "location": 1}}}},
            sort_keys=True,
        )
        (mac_def / "Secure Preferences").write_text(sec_before_str, encoding="utf-8")
        # Seed Violentmonkey in extensions.json as active so Gecko source scan sees VM (enabled, pinned) & ClearURLs (disabled)
        ej_after["addons"].append({
            "id": vm_gid,
            "location": "app-profile",
            "type": "extension",
            "version": "2.31.0",
            "active": True,
            "userDisabled": False,
            "appDisabled": False,
            "path": str(self.zen_prof_dir / "extensions" / f"{vm_gid}.xpi"),
            "defaultLocale": {"name": "Violentmonkey"},
        })
        (self.zen_prof_dir / "extensions.json").write_text(json.dumps(ej_after), encoding="utf-8")
        # Also test uninstalled disabled addon (`Dark Reader` disabled in Zen) -> must NOT create External Extensions/<dr_cid>.json!
        dr_gid = "addon@darkreader.org"
        dr_cid = "eimadpbcbfnmbkopoojfekhnkhdbieeh"
        ej_after["addons"].append({
            "id": dr_gid,
            "location": "app-profile",
            "type": "extension",
            "version": "4.9.96",
            "active": False,
            "userDisabled": True,
            "appDisabled": False,
            "defaultLocale": {"name": "Dark Reader"},
        })
        (self.zen_prof_dir / "extensions.json").write_text(json.dumps(ej_after), encoding="utf-8")

        bundle_v22 = mod.export_sessions_to_bundle_dict(
            source_selector=str(self.zen_root),
            selected_base_domains=[],
            include_cookies=False,
            include_local_storage=False,
            include_extensions=True,
            selected_extension_ids=[vm_gid, dr_gid],
        )
        b_exts = {e["source_id"]: e for e in bundle_v22["extensions"]}
        self.assertTrue(b_exts[vm_gid]["enabled"])
        self.assertTrue(b_exts[vm_gid]["pinned"])
        self.assertFalse(b_exts[dr_gid]["enabled"])

        mod.run_universal_session_migration(
            bundle_data=bundle_v22,
            target_selector=str(mac_chr),
            selected_base_domains=[],
            include_cookies=False,
            include_local_storage=False,
            include_extensions=True,
            install_missing_extensions=True,
            dry_run=False,
        )
        # MAC-protected Secure Preferences MUST remain byte-for-byte untouched!
        self.assertEqual((mac_def / "Secure Preferences").read_text(encoding="utf-8"), sec_before_str)
        # Enabled Violentmonkey wrote External Extensions/<vm_cid>.json and pinned_extensions in plain Preferences
        self.assertTrue((mac_chr / "User Data" / "External Extensions" / f"{vm_cid}.json").is_file())
        # Disabled Dark Reader did NOT write External Extensions/<dr_cid>.json, and appears in kept-disabled guide section!
        self.assertFalse((mac_chr / "User Data" / "External Extensions" / f"{dr_cid}.json").exists())
        plain_p_after = json.loads((mac_def / "Preferences").read_text(encoding="utf-8"))
        self.assertIn(vm_cid, plain_p_after["extensions"]["pinned_extensions"])
        guide_txt = (mac_chr / "User Data" / "Migrated Extensions" / "install_pending_extensions.html").read_text(encoding="utf-8")
        self.assertIn("来源未开启拓展", guide_txt)
        self.assertIn("Dark Reader", guide_txt)

        # 5. Rollback Zen backup removes newly created extension-preferences.json & sideloaded XPIs
        mod.rollback_zen_backup(zp_init)
        self.assertFalse((self.zen_prof_dir / "extension-preferences.json").exists())
        self.assertFalse((self.zen_prof_dir / "extensions" / f"{sa_gid}.xpi").exists())

    def test_12_v023_discord_hidetoken_mv3_webext_cache_and_idb_v27_self_healing(self) -> None:
        now_us = int(time.time() * 1_000_000)

        # 1. Discord active-tab hideToken() LevelDB tombstone recovery vs explicit logout non-resurrection
        disc_arc = self.root / "DiscordArc" / "User Data"
        disc_def = disc_arc / "Default"
        self._create_arc_db(disc_def / "Network" / "Cookies", [])
        ldb_dir = disc_def / "Local Storage" / "leveldb"
        ldb_dir.mkdir(parents=True, exist_ok=True)

        uid = "1000000000000000001"
        real_tok = "mock_discord_auth_fixture_value_for_unit_test_01"
        multi_logged_in = json.dumps({"_state": {"users": [{"id": uid, "tokenStatus": 2}]}, "_version": 2})

        def _ls_key(k: str) -> bytes:
            return b"_https://discord.com\x00\x01" + k.encode("utf-8")

        def _ls_val(v: str) -> bytes:
            return b"\x01" + v.encode("utf-8")

        b1, s1 = mod.build_leveldb_write_batches(
            [
                (b"VERSION", b"1"),
                (_ls_key("user_id_cache"), _ls_val(json.dumps(uid))),
                (_ls_key("MultiAccountStore"), _ls_val(multi_logged_in)),
                (_ls_key("token"), _ls_val(json.dumps(real_tok))),
                (_ls_key("tokens"), _ls_val(json.dumps({uid: real_tok}))),
            ],
            start_seq=10,
        )
        b2, s2 = mod.build_leveldb_write_batches(
            [
                (_ls_key("token"), None),
                (_ls_key("tokens"), None),
            ],
            start_seq=s1 + 1,
        )
        (ldb_dir / "000003.log").write_bytes(b1 + b2)
        (ldb_dir / "MANIFEST-000001").write_bytes(
            mod.build_leveldb_manifest_bytes("leveldb.BytewiseComparator", log_num=3, next_file_num=4, last_seq=s2)
        )
        (ldb_dir / "CURRENT").write_text("MANIFEST-000001\n", encoding="utf-8")

        ls_map, _ = mod.read_arc_profile_local_storage(disc_def, use_cache=False)
        self.assertEqual(json.loads(ls_map["https://discord.com"]["token"]), real_tok)
        self.assertEqual(json.loads(ls_map["https://discord.com"]["tokens"])[uid], real_tok)

        b3, s3 = mod.build_leveldb_write_batches(
            [(_ls_key("user_id_cache"), _ls_val("null"))],
            start_seq=s2 + 1,
        )
        (ldb_dir / "000003.log").write_bytes(b1 + b2 + b3)
        (ldb_dir / "MANIFEST-000001").write_bytes(
            mod.build_leveldb_manifest_bytes("leveldb.BytewiseComparator", log_num=3, next_file_num=4, last_seq=s3)
        )
        ls_logged_out, _ = mod.read_arc_profile_local_storage(disc_def, use_cache=False)
        self.assertNotIn("token", ls_logged_out.get("https://discord.com", {}))

        z_profs = mod.discover_zen_profiles(self.zen_root)
        zp = z_profs[0]
        disc_spec = mod.build_gecko_origin_spec("https://discord.com", 0)
        assert disc_spec is not None
        st_seed = mod.ProfileImportStats("Default", "Default", 0, "默认")
        mod.apply_local_storage_to_zen(
            zp,
            [([(disc_spec, {"user_id_cache": json.dumps(uid), "token": json.dumps(real_tok), "tokens": json.dumps({uid: real_tok})}, now_us)], st_seed)],
            conflict_policy="overwrite",
            now_us=now_us,
        )
        disc_odir = self.zen_prof_dir / "storage" / "default" / disc_spec.dir_name
        (disc_odir / "ls" / "usage").write_bytes(b"stale_usage")
        (disc_odir / "cache" / "morgue").mkdir(parents=True, exist_ok=True)
        mod.apply_local_storage_to_zen(
            zp,
            [([(disc_spec, {"user_id_cache": json.dumps(uid), "MultiAccountStore": multi_logged_in}, now_us + 10)], st_seed)],
            conflict_policy="overwrite",
            now_us=now_us + 10,
        )
        self.assertTrue((disc_odir / "ls" / "usage").is_file())
        self.assertEqual((disc_odir / "ls" / "usage").read_bytes()[:4], b"\x42\x0a\x42\x0a")
        self.assertEqual(len((disc_odir / "ls" / "usage").read_bytes()), 12)
        self.assertFalse((disc_odir / "cache").exists())
        zen_ls_after, _ = mod.read_gecko_profile_local_storage(self.zen_prof_dir, use_cache=False)
        self.assertEqual(json.loads(zen_ls_after[0]["https://discord.com"]["token"]), real_tok)

        # 2. Stylebot MV3 (<all_urls> in origins & permissions) + webext.sc.lz4 invalidation + IDB v27 auto_locale self-healing
        sb_cid = "oiaejidbmkiecgbjeifoejpgmdaleoha"
        sb_gid = "{52bda3fd-dc48-4b3d-a7b9-58af57879f1e}"
        sb_ext_dir = disc_def / "Extensions" / sb_cid / "4.5.0_0"
        sb_ext_dir.mkdir(parents=True, exist_ok=True)
        (sb_ext_dir / "manifest.json").write_text(
            json.dumps({
                "manifest_version": 3,
                "name": "Stylebot",
                "version": "4.5.0",
                "permissions": ["storage", "activeTab", "scripting"],
                "host_permissions": ["<all_urls>", "https://stylebot.dev/*"],
                "content_scripts": [{"matches": ["<all_urls>"], "js": ["inject.js"], "run_at": "document_start"}],
            }),
            encoding="utf-8",
        )
        (sb_ext_dir / "inject.js").write_text("console.log('stylebot');", encoding="utf-8")
        (disc_def / "Preferences").write_text(
            json.dumps({
                "extensions": {
                    "settings": {
                        sb_cid: {
                            "state": 1,
                            "location": 1,
                            "path": f"{sb_cid}/4.5.0_0",
                            "manifest": {"name": "Stylebot", "version": "4.5.0", "manifest_version": 3},
                        }
                    }
                }
            }),
            encoding="utf-8",
        )
        mod._write_chromium_json_leveldb_dir(
            disc_def / "Local Extension Settings" / sb_cid,
            {
                "chromiumVariant": "arc",
                "sidePaneltabId": 419505324,
                "isFirefox": False,
                "options": {"mode": "code"},
                "styles": {"web.telegram.org": {"css": "body{opacity:0.99;}", "enabled": True}},
            },
            conflict_policy="overwrite",
        )
        mod._write_chromium_json_leveldb_dir(
            disc_def / "Sync Extension Settings" / sb_cid,
            {"syncFlag": True, "chromiumVariant": "arc"},
            conflict_policy="overwrite",
        )

        (self.zen_prof_dir / "prefs.js").write_text(
            'user_pref("xpinstall.signatures.required", false);\n'
            'user_pref("extensions.webextensions.uuids", "{\\"legacy@migrated.local\\":\\"11111111-2222-3333-4444-555555555555\\"}");\n',
            encoding="utf-8",
        )
        sb_xpi = self.zen_prof_dir / "extensions" / f"{sb_gid}.xpi"
        mod._package_unpacked_dir_as_xpi(sb_ext_dir, sb_gid, sb_xpi)
        (self.zen_prof_dir / "extensions.json").write_text(
            json.dumps({
                "schemaVersion": 37,
                "addons": [
                    {
                        "id": sb_gid,
                        "location": "app-profile",
                        "type": "extension",
                        "manifestVersion": 3,
                        "foreignInstall": True,
                        "active": True,
                        "userDisabled": False,
                        "requestedPermissions": {"permissions": ["storage"], "origins": ["<all_urls>", "https://stylebot.dev/*"]},
                    },
                    {
                        "id": "gemini-voyager@nagi-ovo",
                        "location": "app-profile",
                        "type": "extension",
                        "manifestVersion": 3,
                        "foreignInstall": True,
                        "active": True,
                        "userDisabled": False,
                        "requestedPermissions": {"permissions": ["storage"], "origins": ["https://gemini.google.com/*"]},
                    },
                ],
            }),
            encoding="utf-8",
        )

        leg_mdir = self.zen_prof_dir / "storage" / "default" / "moz-extension+++11111111-2222-3333-4444-555555555555^userContextId=4294967295"
        (leg_mdir / "idb").mkdir(parents=True, exist_ok=True)
        leg_sq = leg_mdir / "idb" / "3647222921wleabcEoxlt-eengsairo.sqlite"
        c_leg = sqlite3.connect(str(leg_sq))
        c_leg.executescript(
            """
            PRAGMA page_size = 32768;
            PRAGMA user_version = 432;
            CREATE TABLE database( name TEXT PRIMARY KEY, origin TEXT NOT NULL, version INTEGER NOT NULL DEFAULT 0, last_vacuum_time INTEGER NOT NULL DEFAULT 0, last_analyze_time INTEGER NOT NULL DEFAULT 0, last_vacuum_size INTEGER NOT NULL DEFAULT 0) WITHOUT ROWID;
            CREATE TABLE object_store( id INTEGER PRIMARY KEY, auto_increment INTEGER NOT NULL DEFAULT 0, name TEXT NOT NULL, key_path TEXT );
            CREATE TABLE object_store_index( id INTEGER PRIMARY KEY, object_store_id INTEGER NOT NULL, name TEXT NOT NULL, key_path TEXT NOT NULL, unique_index INTEGER NOT NULL, multientry INTEGER NOT NULL, locale TEXT, auto_locale BOOLEAN, FOREIGN KEY (object_store_id) REFERENCES object_store(id) );
            CREATE TABLE object_data( object_store_id INTEGER NOT NULL, key BLOB NOT NULL, index_data_values BLOB DEFAULT NULL, file_ids TEXT, data BLOB NOT NULL, PRIMARY KEY (object_store_id, key), FOREIGN KEY (object_store_id) REFERENCES object_store(id) ) WITHOUT ROWID;
            CREATE TABLE index_data( index_id INTEGER NOT NULL, value BLOB NOT NULL, object_data_key BLOB NOT NULL, object_store_id INTEGER NOT NULL, value_locale BLOB, PRIMARY KEY (index_id, value, object_data_key) ) WITHOUT ROWID;
            CREATE TABLE unique_index_data( index_id INTEGER NOT NULL, value BLOB NOT NULL, object_store_id INTEGER NOT NULL, object_data_key BLOB NOT NULL, value_locale BLOB, PRIMARY KEY (index_id, value) ) WITHOUT ROWID;
            CREATE TABLE file (id INTEGER PRIMARY KEY, refcount INTEGER NOT NULL);
            INSERT INTO database VALUES ('webExtensions-storage-local', 'moz-extension://11111111-2222-3333-4444-555555555555^userContextId=4294967295', 1, 0, 0, 0);
            INSERT INTO object_store VALUES (1, 0, 'storage-local-data', NULL);
            """
        )
        c_leg.execute(
            "INSERT INTO object_data VALUES (1, ?, NULL, NULL, ?)",
            (mod.encode_gecko_idb_key("savedRule"), mod.snappy_compress(mod.encode_spidermonkey_structured_clone({"ok": 42}))),
        )
        c_leg.commit()
        c_leg.close()

        prof_sc = self.zen_prof_dir / "startupCache" / "webext.sc.lz4"
        local_sc = self.zen_prof_dir.parent / "Caches" / self.zen_prof_dir.name / "startupCache" / "webext.sc.lz4"
        prof_sc.parent.mkdir(parents=True, exist_ok=True)
        local_sc.parent.mkdir(parents=True, exist_ok=True)
        prof_sc.write_bytes(b"stale_webext_cache")
        local_sc.write_bytes(b"stale_local_webext_cache")

        mod.run_universal_session_migration(
            source_selector=str(disc_arc),
            target_selector=str(self.zen_root),
            selected_base_domains=[],
            include_cookies=False,
            include_local_storage=False,
            include_extensions=True,
            selected_extension_ids=[sb_cid],
            dry_run=False,
        )

        self.assertFalse(prof_sc.exists())
        self.assertFalse(local_sc.exists())

        ep_v23 = mod._read_gecko_extension_preferences(self.zen_prof_dir)
        self.assertIn("<all_urls>", ep_v23[sb_gid]["origins"])
        self.assertIn("<all_urls>", ep_v23[sb_gid]["permissions"])
        self.assertIn("https://gemini.google.com/*", ep_v23["gemini-voyager@nagi-ovo"]["origins"])

        sb_cfg_zen = mod.read_gecko_extension_config(self.zen_prof_dir, sb_gid)
        self.assertNotIn("chromiumVariant", sb_cfg_zen["storage_local"])
        self.assertNotIn("sidePaneltabId", sb_cfg_zen["storage_local"])
        self.assertIs(sb_cfg_zen["storage_local"]["isFirefox"], True)
        self.assertEqual(
            sb_cfg_zen["storage_local"]["styles"]["web.telegram.org"]["css"],
            "body{opacity:0.99;}",
        )
        self.assertNotIn("chromiumVariant", sb_cfg_zen["storage_sync"])
        self.assertIs(sb_cfg_zen["storage_sync"]["syncFlag"], True)

        c_ss = sqlite3.connect(str(self.zen_prof_dir / "storage-sync-v2.sqlite"))
        try:
            self.assertEqual(c_ss.execute("PRAGMA user_version").fetchone()[0], 2)
        finally:
            c_ss.close()

        sb_uid = mod._parse_gecko_uuids_from_prefs(self.zen_prof_dir)[sb_gid]
        sb_sq = self.zen_prof_dir / "storage" / "default" / f"moz-extension+++{sb_uid}^userContextId=4294967295" / "idb" / "3647222921wleabcEoxlt-eengsairo.sqlite"
        for check_sq in (sb_sq, leg_sq):
            c_chk = sqlite3.connect(str(check_sq))
            try:
                cols = {r[1] for r in c_chk.execute("PRAGMA table_info(object_store_index)").fetchall()}
                self.assertIn("is_auto_locale", cols)
                self.assertNotIn("auto_locale", cols)
                self.assertEqual(c_chk.execute("PRAGMA page_size").fetchone()[0], 4096)
                trigs = {r[0] for r in c_chk.execute("SELECT name FROM sqlite_master WHERE type='trigger'").fetchall()}
                self.assertIn("object_data_insert_trigger", trigs)
                self.assertIn("file_update_trigger", trigs)
            finally:
                c_chk.close()
        self.assertEqual(mod.read_gecko_extension_config(self.zen_prof_dir, "legacy@migrated.local")["storage_local"], {"savedRule": {"ok": 42}})

    def test_discord_splash_hang_fixes_cache2_quota_partitioned_waf_and_macos_launch(self) -> None:
        # 1. Seed storage.sqlite with cache.valid = 1 and existing https://discord.com row (with stale C196608)
        st_db = self.zen_prof_dir / "storage.sqlite"
        sc = sqlite3.connect(str(st_db))
        sc.executescript(
            """
            DROP TABLE IF EXISTS origin;
            DROP TABLE IF EXISTS repository;
            DROP TABLE IF EXISTS cache;
            DROP TABLE IF EXISTS database;
            CREATE TABLE database (cache_version INTEGER NOT NULL DEFAULT 4);
            INSERT INTO database VALUES (4);
            CREATE TABLE cache (valid INTEGER NOT NULL DEFAULT 0, build_id TEXT NOT NULL DEFAULT '');
            INSERT INTO cache VALUES (1, '20261219014157');
            CREATE TABLE repository (id INTEGER PRIMARY KEY, name TEXT NOT NULL);
            INSERT INTO repository VALUES (0, 'persistent'), (1, 'temporary'), (2, 'default'), (3, 'private');
            CREATE TABLE origin (
                repository_id INTEGER NOT NULL,
                suffix TEXT,
                group_ TEXT NOT NULL,
                origin TEXT NOT NULL,
                client_usages TEXT NOT NULL,
                usage INTEGER NOT NULL,
                last_access_time INTEGER NOT NULL,
                last_maintenance_date INTEGER NOT NULL,
                metadata_flags INTEGER NOT NULL,
                PRIMARY KEY (repository_id, origin)
            );
            INSERT INTO origin VALUES (2, '', 'discord.com', 'https://discord.com', 'C196608 L1024', 197632, 100, 20805, 3);
            """
        )
        sc.commit()
        sc.close()

        disc_origin_dir = self.zen_prof_dir / "storage" / "default" / "https+++discord.com"
        (disc_origin_dir / "cache").mkdir(parents=True, exist_ok=True)
        (disc_origin_dir / "cache" / "caches.sqlite").write_bytes(b"stale_libdiscore_cache")
        (disc_origin_dir / "idb").mkdir(parents=True, exist_ok=True)
        (disc_origin_dir / "idb" / "stale.sqlite").write_bytes(b"stale_discord_idb")

        # 2. Seed partitioned CHIPS cf_clearance & __cf_bm in Zen cookies.sqlite
        ck_conn = sqlite3.connect(str(self.zen_prof_dir / "cookies.sqlite"))
        mod._ensure_moz_cookies_initialized(ck_conn)
        now_ms = int((time.time() + 3600) * 1000)
        ck_conn.execute(
            "INSERT OR REPLACE INTO moz_cookies (originAttributes, name, value, host, path, expiry, lastAccessed, creationTime, isSecure, isHttpOnly, sameSite, schemeMap, updateTime) "
            "VALUES ('^partitionKey=%28https%2Cdiscord.com%29', 'cf_clearance', 'stale_part_cf', '.discord.com', '/', ?, 80, 8001, 1, 1, 0, 2, 80)",
            (now_ms,),
        )
        ck_conn.execute(
            "INSERT OR REPLACE INTO moz_cookies (originAttributes, name, value, host, path, expiry, lastAccessed, creationTime, isSecure, isHttpOnly, sameSite, schemeMap, updateTime) "
            "VALUES ('^partitionKey=%28https%2Cdiscord.com%29', '__cf_bm', 'stale_part_bm', '.discordapp.com', '/', ?, 81, 8002, 1, 1, 0, 2, 81)",
            (now_ms,),
        )
        ck_conn.execute(
            "INSERT OR REPLACE INTO moz_cookies (originAttributes, name, value, host, path, expiry, lastAccessed, creationTime, isSecure, isHttpOnly, sameSite, schemeMap, updateTime) "
            "VALUES ('', '__dcfduid', 'keep_discord_cookie', 'discord.com', '/', ?, 82, 8003, 1, 1, 1, 2, 82)",
            (now_ms,),
        )
        ck_conn.commit()
        ck_conn.close()

        # 3. Seed LocalCache/cache2/entries with stale Discord HTML + partitioned discordapp + unrelated github entry
        local_c2 = self.zen_prof_dir.parent / "Caches" / self.zen_prof_dir.name / "cache2" / "entries"
        local_c2.mkdir(parents=True, exist_ok=True)

        def _write_fake_cache2_entry(fname: str, body: bytes, key_bytes: bytes) -> Path:
            p = local_c2 / fname
            meta = b"\x00" * 36 + key_bytes + b"\x00response-head\x00HTTP/2 200 \r\ncache-control: private\r\n\x00"
            p.write_bytes(body + meta + struct.pack(">I", len(body)))
            return p

        e_disc = _write_fake_cache2_entry("BD8BF9D2323A0000000000000000000000000001", b"<html>injected</html>", b":https://discord.com/channels/@me")
        e_cdn = _write_fake_cache2_entry("BD8BF9D2323A0000000000000000000000000002", b"asset_bytes", b"O^partitionKey=%28https%2Cdiscord.com%29:https://cdn.discordapp.com/assets/a.js")
        e_gh = _write_fake_cache2_entry("BD8BF9D2323A0000000000000000000000000003", b"github_ok", b":https://github.com/dashboard")

        alt_svc = self.zen_prof_dir / "AlternateServices.txt"
        alt_svc.write_text("0\tdiscord.com:443\th3:443\n0\tgithub.com:443\th3:443\n", encoding="utf-8")
        (self.zen_prof_dir / "prefs.js").write_text(
            'user_pref("network.dns.disablePrefetch", true);\nuser_pref("network.http.max-persistent-connections-per-proxy", 32);\n',
            encoding="utf-8",
        )
        zen_sess_payload = {
            "tabs": [
                {
                    "entries": [
                        {
                            "url": "https://discord.com/channels/@me",
                            "title": "Discord",
                            "cacheKey": 99,
                            "csp": "stale-csp",
                            "docshellUUID": "{old-uuid}",
                            "triggeringPrincipal_base64": '{"1":{"0":"https://discord.com/channels/@me"}}',
                        }
                    ],
                    "index": 1,
                    "pinned": True,
                    "zenWorkspace": "{ws-fun}",
                    "zenSyncId": "sync-discord-1",
                    "groupId": "grp-1",
                    "storage": {"https://discord.com": {"stale_ss": "1"}},
                    "wireframe": {"rects": []},
                    "_zenPinnedInitialState": {
                        "entry": {"url": "https://discord.com/channels/@me", "title": "Discord", "cacheKey": 99, "csp": "stale-csp"}
                    },
                },
                {
                    "entries": [{"url": "https://github.com/notifications", "title": "GitHub", "cacheKey": 42}],
                    "index": 1,
                    "pinned": True,
                    "storage": {"https://github.com": {"keep_gh": "1"}},
                },
            ]
        }
        (self.zen_prof_dir / "zen-sessions.jsonlz4").write_bytes(
            compress_mozlz4_literals(json.dumps(zen_sess_payload).encode("utf-8"))
        )

        # 4. Build Chromium source with Discord auth + Chromium-bound keys that must be stripped
        disc_src = self.root / "ArcDiscordV24"
        disc_def = disc_src / "User Data" / "Default"
        (disc_def / "Network").mkdir(parents=True, exist_ok=True)
        (disc_src / "User Data" / "Local State").write_text(json.dumps({"profile": {"info_cache": {"Default": {"name": "Default"}}}}), encoding="utf-8")
        c_arc = sqlite3.connect(str(disc_def / "Network" / "Cookies"))
        mod._ensure_chromium_cookies_initialized(c_arc)
        c_arc.close()

        uid = "1000000000000000002"
        tok_val = "mock_discord_auth_fixture_value_for_unit_test_02"
        ls_dir = disc_def / "Local Storage" / "leveldb"
        ls_dir.mkdir(parents=True, exist_ok=True)
        b_disc, s_disc = mod.build_leveldb_write_batches(
            [
                (b"VERSION", b"1"),
                (b"_https://discord.com\x00\x01token", mod.encode_chromium_domstorage_string(json.dumps(tok_val))),
                (b"_https://discord.com\x00\x01tokens", mod.encode_chromium_domstorage_string(json.dumps({uid: tok_val}))),
                (b"_https://discord.com\x00\x01user_id_cache", mod.encode_chromium_domstorage_string(json.dumps(uid))),
                (
                    b"_https://discord.com\x00\x01MultiAccountStore",
                    mod.encode_chromium_domstorage_string(json.dumps({"_state": {"users": [{"id": uid, "tokenStatus": 2}]}}, separators=(",", ":"))),
                ),
                (b"_https://discord.com\x00\x01deviceProperties", mod.encode_chromium_domstorage_string(json.dumps({"os": "Mac OS X", "browser": "Chrome"}))),
                (b"_https://discord.com\x00\x01devicePropertiesVersion", mod.encode_chromium_domstorage_string("1")),
                (b"_https://discord.com\x00\x01gateway_encoding_override", mod.encode_chromium_domstorage_string('"etf"')),
                (b"_https://discord.com\x00\x01ApexExperimentStore", mod.encode_chromium_domstorage_string('{"chromium":1}')),
                (b"_https://discord.com\x00\x01DerivedQosDataStore", mod.encode_chromium_domstorage_string('{"qos":1}')),
                (b"_https://discord.com\x00\x01UserSettingsProtoStore-Cache", mod.encode_chromium_domstorage_string('{"proto":1}')),
                (b"_https://discord.com\x00\x01UIStore", mod.encode_chromium_domstorage_string('{"sidebar":true}')),
            ],
            start_seq=10,
        )
        (ls_dir / "000003.log").write_bytes(b_disc)
        (ls_dir / "MANIFEST-000001").write_bytes(
            mod.build_leveldb_manifest_bytes("leveldb.BytewiseComparator", log_num=3, next_file_num=4, last_seq=s_disc)
        )
        (ls_dir / "CURRENT").write_text("MANIFEST-000001\n", encoding="utf-8")

        # Run with --no-cookies (include_cookies=False) to verify WAF + cache2 + LS + QuotaManager all execute cleanly!
        mod.run_universal_session_migration(
            source_selector=str(disc_src),
            target_selector=str(self.zen_root),
            domain_filters=["discord.com"],
            include_cookies=False,
            include_local_storage=True,
            include_extensions=False,
            strip_waf_cookies=True,
            dry_run=False,
        )

        # Verify cache2 surgical eviction, AlternateServices cleanup, proxy/H2-WS prefs & zen-sessions.jsonlz4 pinned tab sanitization
        self.assertFalse(e_disc.exists())
        self.assertFalse(e_cdn.exists())
        self.assertTrue(e_gh.exists())
        self.assertEqual(alt_svc.read_text(encoding="utf-8").strip(), "0\tgithub.com:443\th3:443")
        prefs_after = (self.zen_prof_dir / "prefs.js").read_text(encoding="utf-8")
        self.assertIn('user_pref("network.http.max-persistent-connections-per-proxy", 256);', prefs_after)
        self.assertIn('user_pref("network.http.max-urgent-start-excessive-connections-per-host", 12);', prefs_after)
        self.assertIn('user_pref("network.http.http2.websockets", false);', prefs_after)
        self.assertIn('user_pref("network.proxy.default_pac_script_socks_version", 5);', prefs_after)
        self.assertIn('user_pref("network.proxy.socks5_remote_dns", true);', prefs_after)
        self.assertIn('user_pref("network.proxy.socks_remote_dns", true);', prefs_after)

        zs_after = json.loads(mod.decompress_mozlz4((self.zen_prof_dir / "zen-sessions.jsonlz4").read_bytes()).decode("utf-8"))
        d_tab_after = zs_after["tabs"][0]
        gh_tab_after = zs_after["tabs"][1]
        self.assertTrue(d_tab_after["pinned"])
        self.assertEqual(d_tab_after["zenWorkspace"], "{ws-fun}")
        self.assertEqual(d_tab_after["zenSyncId"], "sync-discord-1")
        self.assertNotIn("storage", d_tab_after)
        self.assertNotIn("wireframe", d_tab_after)
        self.assertEqual(d_tab_after["entries"][0]["cacheKey"], 0)
        self.assertNotIn("csp", d_tab_after["entries"][0])
        self.assertNotIn("csp", d_tab_after["_zenPinnedInitialState"]["entry"])
        self.assertEqual(gh_tab_after["entries"][0]["cacheKey"], 42)
        self.assertIn("storage", gh_tab_after)

        # Verify stale Discord CacheStorage & IDB removed and QuotaManager cache.valid stayed 1!
        self.assertFalse((disc_origin_dir / "cache").exists())
        self.assertFalse((disc_origin_dir / "idb").exists())
        sc_after = sqlite3.connect(str(st_db))
        try:
            self.assertEqual(sc_after.execute("SELECT valid FROM cache").fetchone()[0], 1)
            cu_val, u_val = sc_after.execute("SELECT client_usages, usage FROM origin WHERE origin='https://discord.com'").fetchone()
            self.assertNotIn("C", cu_val)
            self.assertIn("L", cu_val)
            self.assertGreater(u_val, 0)
        finally:
            sc_after.close()

        # Verify partitioned cf_clearance & __cf_bm purged while __dcfduid kept
        ck_after = sqlite3.connect(str(self.zen_prof_dir / "cookies.sqlite"))
        try:
            rem_names = [r[0] for r in ck_after.execute("SELECT name FROM moz_cookies WHERE host LIKE '%discord%'").fetchall()]
            self.assertEqual(rem_names, ["__dcfduid"])
        finally:
            ck_after.close()

        # Verify Discord LS cross-engine sanitization kept auth & UIStore while stripping Chrome-bound keys
        ls_after = sqlite3.connect(str(disc_origin_dir / "ls" / "data.sqlite"))
        try:
            keys_after = {r[0] for r in ls_after.execute("SELECT key FROM data").fetchall()}
            self.assertIn("token", keys_after)
            self.assertIn("tokens", keys_after)
            self.assertIn("user_id_cache", keys_after)
            self.assertIn("MultiAccountStore", keys_after)
            self.assertIn("UIStore", keys_after)
            for forbidden in ("deviceProperties", "devicePropertiesVersion", "gateway_encoding_override", "ApexExperimentStore", "DerivedQosDataStore", "UserSettingsProtoStore-Cache"):
                self.assertNotIn(forbidden, keys_after)
        finally:
            ls_after.close()

        # Verify brand-new origin not in storage.sqlite DOES invalidate cache.valid -> 0
        new_spec = mod.build_gecko_origin_spec("https://brandnew-site.example", 0)
        assert new_spec is not None
        zp = mod.discover_zen_profiles(self.zen_root)[0]
        mod.apply_local_storage_to_zen(zp, [([(new_spec, {"k": "v"}, 100)], mod.ProfileImportStats("Default", "Default", 0, "Personal"))], now_us=200, dry_run=False)
        sc_new = sqlite3.connect(str(st_db))
        try:
            self.assertEqual(sc_new.execute("SELECT valid FROM cache").fetchone()[0], 0)
        finally:
            sc_new.close()

        # Verify macOS inner Mach-O executable resolves to .app bundle for /usr/bin/open -a
        fake_bundle = self.root / "ZenTest.app" / "Contents" / "MacOS"
        fake_bundle.mkdir(parents=True, exist_ok=True)
        fake_bin = fake_bundle / "zen"
        fake_bin.write_bytes(b"#!/bin/sh\nexit 0\n")
        extracted = mod._extract_outermost_macos_app_bundle(str(fake_bin))
        self.assertEqual(extracted, self.root / "ZenTest.app")

    def test_14_v026_orthogonal_waf_partitioned_catalog_parity_and_zen_session_backups(self) -> None:
        # 1. Build a Chromium source profile containing:
        #    (a) Pure WAF-only partitioned site (`cloudflare.com` -> 1 persistent partitioned `cf_clearance`)
        #    (b) Pure WAF-only session site (`discordapp.net` -> 1 session `_cfuvid`)
        #    (c) Mixed site (`example.org` -> 1 normal persistent `sid` + 1 WAF partitioned `cf_clearance`)
        src_root = self.root / "ArcWafParity" / "User Data"
        src_def = src_root / "Default"
        (src_def / "Network").mkdir(parents=True, exist_ok=True)
        (src_def / "Preferences").write_text('{"profile":{"name":"Default"}}', encoding="utf-8")
        ck_db = src_def / "Network" / "Cookies"
        conn = sqlite3.connect(str(ck_db))
        mod._ensure_chromium_cookies_initialized(conn)
        now_us = int(time.time() * 1_000_000)
        future_cr = now_us + 86400 * 30 * 1_000_000 + mod.CHROMIUM_EPOCH_OFFSET_US
        cr_now = now_us + mod.CHROMIUM_EPOCH_OFFSET_US
        rows = [
            (cr_now + 1, ".cloudflare.com", "", "cf_clearance", "waf_val_1", b"", "/", future_cr, 1, 1, cr_now, 1, 1, 0, -1, 2, 443, cr_now, 0, "https://app.example"),
            (cr_now + 2, ".discordapp.net", "", "_cfuvid", "waf_val_2", b"", "/", 0, 1, 1, cr_now, 0, 1, 0, -1, 2, 443, cr_now, 0, ""),
            (cr_now + 3, ".example.org", "", "sid", "real_session_val", b"", "/", future_cr, 1, 1, cr_now, 1, 1, 0, 1, 2, 443, cr_now, 0, ""),
            (cr_now + 4, ".example.org", "", "cf_clearance", "waf_val_3", b"", "/", future_cr, 1, 1, cr_now, 1, 1, 0, -1, 2, 443, cr_now, 0, "https://example.org"),
        ]
        conn.executemany(
            """
            INSERT INTO cookies (
                creation_utc, host_key, top_frame_site_key, name, value, encrypted_value,
                path, expires_utc, is_secure, is_httponly, last_access_utc, has_expires,
                is_persistent, priority, samesite, source_scheme, source_port,
                last_update_utc, source_type, has_cross_site_ancestor
            ) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)
            """,
            [
                (r[0], r[1], r[19], r[3], r[4], r[5], r[6], r[7], r[8], r[9], r[10], r[11], r[12], r[13], r[14], r[15], r[16], r[17], r[18], 0)
                for r in rows
            ],
        )
        conn.commit()
        conn.close()

        tgt_zen_root = self.root / "ZenParityTarget"
        tgt_zp_dir = tgt_zen_root / "Profiles" / "zp1.Default"
        (tgt_zp_dir / "zen-sessions-backup").mkdir(parents=True, exist_ok=True)
        (tgt_zen_root / "profiles.ini").write_text(
            "[Profile0]\nName=Default\nIsRelative=1\nPath=Profiles/zp1.Default\nDefault=1\n",
            encoding="utf-8",
        )
        (tgt_zp_dir / "prefs.js").write_text('user_pref("network.proxy.default_pac_script_socks_version", 4);\n', encoding="utf-8")

        # Put dirty Discord tab inside zen-sessions-backup/clean.jsonlz4 with plural _zenPinnedInitialState.entries
        backup_clean_lz4 = tgt_zp_dir / "zen-sessions-backup" / "clean.jsonlz4"
        dirty_backup_obj = {
            "tabs": [
                {
                    "pinned": True,
                    "zenWorkspace": "{ws-1}",
                    "storage": {"https://discord.com": {"stale": "1"}},
                    "entries": [{"url": "https://discord.com/channels/@me", "title": "Discord", "cacheKey": 77, "csp": "old"}],
                    "_zenPinnedInitialState": {
                        "entries": [{"url": "https://discord.com/channels/@me", "title": "Discord", "cacheKey": 88, "csp": "old"}],
                        "storage": {"https://discord.com": {"stale": "1"}},
                    },
                }
            ]
        }
        backup_clean_lz4.write_bytes(mod.compress_mozlz4_literals(json.dumps(dirty_backup_obj).encode("utf-8")))

        # Put stale Discord CacheStorage directory without running LS migration (cookies-only migration)
        stale_disc_cache = tgt_zp_dir / "storage" / "default" / "https+++discord.com" / "cache"
        stale_disc_cache.mkdir(parents=True, exist_ok=True)
        (stale_disc_cache / "caches.sqlite").write_bytes(b"stale")

        # 2. Run migration with default strip_waf_cookies=True & include_session=True
        rep = mod.run_universal_session_migration(
            source_selector=str(src_root),
            target_selector=str(tgt_zen_root),
            explicit_passphrase=self.passphrase,
            include_cookies=True,
            include_session=True,
            include_local_storage=True,
            strip_waf_cookies=True,
            dry_run=False,
        )
        self.assertEqual(rep.summary_totals()["added"], 1)  # Only example.org `sid`!
        self.assertEqual(rep.summary_totals()["skipped_waf"], 3)

        # 3. Re-scan catalog (simulating page refresh on http://127.0.0.1:18924/) and verify 0 missing items!
        src_ep = mod.resolve_any_endpoint(str(src_root), for_source=True)
        tgt_ep = mod.resolve_any_endpoint(str(tgt_zen_root), include_storage_counts=False)
        cat = mod.scan_any_site_catalog(src_ep, target_ep=tgt_ep)
        by_bd = {e.base_domain: e for e in cat}

        # Pure WAF sites have 0 usable items when strip_waf_cookies=True, and >0 when strip_waf_cookies=False
        self.assertEqual(mod.usable_site_entry_totals(by_bd["cloudflare.com"], strip_waf_cookies=True)["total"], 0)
        self.assertEqual(mod.usable_site_entry_totals(by_bd["cloudflare.com"], strip_waf_cookies=False)["total"], 1)
        self.assertEqual(mod.usable_site_entry_totals(by_bd["discordapp.net"], strip_waf_cookies=True)["total"], 0)
        self.assertEqual(mod.usable_site_entry_totals(by_bd["discordapp.net"], strip_waf_cookies=False)["total"], 1)

        # Mixed site (`1 normal unpartitioned` + `1 WAF partitioned`) must NEVER double-subtract when BOTH strip_waf=True AND include_partitioned=False!
        self.assertEqual(
            mod.usable_site_entry_totals(by_bd["example.org"], strip_waf_cookies=True, include_partitioned=False)["cookies"],
            1,
        )
        # Missing count across usable basePool after import + reload MUST be 0!
        usable_after = [e for e in cat if mod.usable_site_entry_totals(e, strip_waf_cookies=True)["total"] > 0]
        missing_after = [e for e in usable_after if e.zen_existing_count == 0 and e.zen_ls_key_count == 0 and not e.zen_idb_exists]
        self.assertEqual(len(usable_after), 1)
        self.assertEqual(len(missing_after), 0)

        # Verify zen-sessions-backup/clean.jsonlz4 plural _zenPinnedInitialState.entries sanitized, socks5 prefs upgraded, and Discord CacheStorage purged!
        self.assertFalse(stale_disc_cache.exists())
        clean_after = json.loads(mod.decompress_mozlz4(backup_clean_lz4.read_bytes()).decode("utf-8"))
        self.assertNotIn("storage", clean_after["tabs"][0]["_zenPinnedInitialState"])
        self.assertEqual(clean_after["tabs"][0]["_zenPinnedInitialState"]["entries"][0]["cacheKey"], 0)
        prefs_txt = (tgt_zp_dir / "prefs.js").read_text(encoding="utf-8")
        self.assertIn('user_pref("network.proxy.default_pac_script_socks_version", 5);', prefs_txt)
        self.assertIn('user_pref("browser.tabs.unloadOnLowMemory", false);', prefs_txt)

    def test_15_v027_discord_bidirectional_token_freshness_dbind_and_zen_tab_unload_guard(self) -> None:
        import base64

        def _mk_tok(uid_num: int, issued_unix_sec: int, label: str) -> str:
            p0 = base64.urlsafe_b64encode(str(uid_num).encode("ascii")).decode("ascii").rstrip("=")
            rel_sec = max(1, int(issued_unix_sec - 1_293_840_000))
            p1 = base64.urlsafe_b64encode(rel_sec.to_bytes(4, "big")).decode("ascii").rstrip("=")
            return f"{p0}.{p1}.synthetic_unit_test_hmac_{label}"

        uid_num = 1086556679329558568
        uid_str = str(uid_num)
        tok_2023 = _mk_tok(uid_num, 1_702_761_486, "v1_2023")
        tok_2026_a = _mk_tok(uid_num, 1_797_765_000, "v2_2026a")
        tok_2026_b = _mk_tok(uid_num, 1_797_850_000, "v3_2026b")
        tok_2026_c = _mk_tok(uid_num, 1_797_930_000, "v4_2026c")
        tok_2026_d = _mk_tok(uid_num, 1_798_010_000, "v5_2026d")

        parsed_uid, parsed_ts = mod._parse_discord_token_meta(tok_2023)
        self.assertEqual(parsed_uid, uid_str)
        self.assertEqual(parsed_ts, 1_702_761_486)

        now_us = int(time.time() * 1_000_000)
        cr_now = now_us + mod.CHROMIUM_EPOCH_OFFSET_US
        future_cr = now_us + 86400 * 30 * 1_000_000 + mod.CHROMIUM_EPOCH_OFFSET_US

        def _seed_chromium_discord(root_dir: Path, tok: str, dbind_val: str, install_id: str) -> Path:
            p_def = root_dir / "Default"
            (p_def / "Network").mkdir(parents=True, exist_ok=True)
            (p_def / "Preferences").write_text('{"profile":{"name":"Default"}}', encoding="utf-8")
            ck_db = p_def / "Network" / "Cookies"
            conn = sqlite3.connect(str(ck_db))
            mod._ensure_chromium_cookies_initialized(conn)
            conn.execute("DELETE FROM cookies")
            ck_rows = [
                (cr_now + 1, "discord.com", "", "__dcfduid", "dcf_ok", b"", "/", future_cr, 1, 1, cr_now, 1, 1, 0, -1, 2, 443, cr_now, 0, 0),
                (cr_now + 2, "discord.com", "", "dbind", dbind_val, b"", "/", future_cr, 1, 1, cr_now, 1, 1, 0, -1, 2, 443, cr_now, 0, 0),
            ]
            conn.executemany(
                """
                INSERT INTO cookies (
                    creation_utc, host_key, top_frame_site_key, name, value, encrypted_value,
                    path, expires_utc, is_secure, is_httponly, last_access_utc, has_expires,
                    is_persistent, priority, samesite, source_scheme, source_port,
                    last_update_utc, source_type, has_cross_site_ancestor
                ) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)
                """,
                ck_rows,
            )
            conn.commit()
            conn.close()

            ap = mod.ArcProfileInfo("Default", "Default", "", p_def, ck_db)
            kv = {
                "token": json.dumps(tok),
                "tokens": json.dumps({uid_str: tok}),
                "user_id_cache": json.dumps(uid_str),
                "MultiAccountStore": json.dumps({"_state": {"users": [{"id": uid_str, "username": "tester", "tokenStatus": 2}]}}),
                "installation_id_v3": json.dumps(install_id),
                "deviceProperties": json.dumps({"os": "Mac OS X", "browser": "Chrome"}),
            }
            st = mod.ProfileImportStats("Default", "Default", 0, "Default")
            mod.apply_local_storage_to_chromium(
                ap,
                [([("https://discord.com", kv, now_us)], st)],
                conflict_policy="overwrite",
                source_engine="chromium",
                now_us=now_us,
            )
            return p_def

        src_arc = self.root / "ArcDiscordV027"
        _seed_chromium_discord(src_arc, tok_2023, "arc_dbind_1", "arc_install_1")

        tgt_zen = self.root / "ZenDiscordV027"
        zp_dir = tgt_zen / "Profiles" / "z1.Default"
        zp_dir.mkdir(parents=True, exist_ok=True)
        (tgt_zen / "profiles.ini").write_text(
            "[Profile0]\nName=Default\nIsRelative=1\nPath=Profiles/z1.Default\nDefault=1\n",
            encoding="utf-8",
        )
        (zp_dir / "prefs.js").write_text('user_pref("browser.tabs.unloadOnLowMemory", true);\n', encoding="utf-8")

        # 1. Cross-engine Chromium -> Gecko: strips `dbind` & `installation_id_v3`, writes `unloadOnLowMemory=false` & `permissions.sqlite`
        mod.run_universal_session_migration(
            source_selector=str(src_arc),
            target_selector=str(tgt_zen),
            explicit_passphrase=self.passphrase,
            conflict_policy="overwrite",
            dry_run=False,
        )
        z_ls1, _ = mod.read_gecko_profile_local_storage(zp_dir, use_cache=False)
        z_disc1 = z_ls1[0]["https://discord.com"]
        self.assertEqual(json.loads(z_disc1["token"]), tok_2023)
        self.assertNotIn("installation_id_v3", z_disc1)
        self.assertNotIn("deviceProperties", z_disc1)

        z_ck_conn = sqlite3.connect(str(zp_dir / "cookies.sqlite"))
        z_ck_names = {r[0]: r[1] for r in z_ck_conn.execute("SELECT name, value FROM moz_cookies WHERE host LIKE '%discord%'").fetchall()}
        z_ck_conn.close()
        self.assertIn("__dcfduid", z_ck_names)
        self.assertNotIn("dbind", z_ck_names)

        prefs_after = (zp_dir / "prefs.js").read_text(encoding="utf-8")
        self.assertIn('user_pref("browser.tabs.unloadOnLowMemory", false);', prefs_after)
        perm_conn = sqlite3.connect(str(zp_dir / "permissions.sqlite"))
        perm_rows = dict(
            perm_conn.execute(
                "SELECT type, permission FROM moz_perms WHERE origin = 'https://discord.com'"
            ).fetchall()
        )
        perm_conn.close()
        self.assertEqual(perm_rows.get("persistent-storage"), 1)
        self.assertEqual(perm_rows.get("cookie"), 1)

        # 2. User re-logs into Zen with NEWER `tok_2026_a` + Zen's own `dbind`; re-running Arc(tok_2023) -> Zen(overwrite) MUST NOT clobber Zen!
        zp_info = mod.resolve_any_endpoint(str(tgt_zen), for_source=True).gecko_profiles[0]
        spec_d = mod.build_gecko_origin_spec("https://discord.com", 0)
        assert spec_d is not None
        zen_fresh_kv = {
            "token": json.dumps(tok_2026_a),
            "tokens": json.dumps({uid_str: tok_2026_a}),
            "user_id_cache": json.dumps(uid_str),
            "MultiAccountStore": json.dumps({"_state": {"users": [{"id": uid_str, "username": "tester", "tokenStatus": 2}]}}),
            "installation_id_v3": json.dumps("zen_install_fresh"),
            "deviceProperties": json.dumps({"os": "Mac OS X", "browser": "Firefox"}),
        }
        mod.apply_local_storage_to_zen(
            zp_info,
            [([(spec_d, zen_fresh_kv, now_us + 10_000_000)], mod.ProfileImportStats("z", "z", 0, "Default"))],
            conflict_policy="overwrite",
            source_engine="gecko",
            now_us=now_us + 10_000_000,
        )
        z_ck_conn = sqlite3.connect(str(zp_dir / "cookies.sqlite"))
        z_ck_conn.execute(
            "INSERT INTO moz_cookies (originAttributes, name, value, host, path, expiry, lastAccessed, creationTime, isSecure, isHttpOnly, sameSite, schemeMap) VALUES ('', 'dbind', 'zen_fresh_dbind', 'discord.com', '/', ?, ?, ?, 1, 1, 0, 2)",
            ((now_us // 1000) + 86400_000, now_us, now_us),
        )
        z_ck_conn.commit()
        z_ck_conn.close()

        mod.run_universal_session_migration(
            source_selector=str(src_arc),
            target_selector=str(tgt_zen),
            explicit_passphrase=self.passphrase,
            conflict_policy="overwrite",
            dry_run=False,
        )
        z_ls2, _ = mod.read_gecko_profile_local_storage(zp_dir, use_cache=False)
        self.assertEqual(json.loads(z_ls2[0]["https://discord.com"]["token"]), tok_2026_a)
        self.assertEqual(json.loads(z_ls2[0]["https://discord.com"]["installation_id_v3"]), "zen_install_fresh")
        z_ck_conn = sqlite3.connect(str(zp_dir / "cookies.sqlite"))
        z_ck_names2 = {r[0]: r[1] for r in z_ck_conn.execute("SELECT name, value FROM moz_cookies WHERE host LIKE '%discord%'").fetchall()}
        z_ck_conn.close()
        self.assertEqual(z_ck_names2.get("dbind"), "zen_fresh_dbind")

        # 3. User logs into Arc with EVEN NEWER `tok_2026_b`; Arc -> Zen MUST upgrade Zen to `tok_2026_b` and purge old `dbind`!
        _seed_chromium_discord(src_arc, tok_2026_b, "arc_dbind_2", "arc_install_2")
        mod.run_universal_session_migration(
            source_selector=str(src_arc),
            target_selector=str(tgt_zen),
            explicit_passphrase=self.passphrase,
            conflict_policy="overwrite",
            dry_run=False,
        )
        z_ls3, _ = mod.read_gecko_profile_local_storage(zp_dir, use_cache=False)
        self.assertEqual(json.loads(z_ls3[0]["https://discord.com"]["token"]), tok_2026_b)
        self.assertNotIn("installation_id_v3", z_ls3[0]["https://discord.com"])
        z_ck_conn = sqlite3.connect(str(zp_dir / "cookies.sqlite"))
        z_ck_names3 = {r[0]: r[1] for r in z_ck_conn.execute("SELECT name, value FROM moz_cookies WHERE host LIKE '%discord%'").fetchall()}
        z_ck_conn.close()
        self.assertNotIn("dbind", z_ck_names3)

        # 4. Reverse direction Gecko -> Chromium: protect newer Chromium `tok_2026_c`, then upgrade when Gecko has `tok_2026_d`!
        tgt_chr = self.root / "ChrDiscordTargetV027"
        tgt_chr_def = _seed_chromium_discord(tgt_chr, tok_2026_c, "chr_fresh_dbind", "chr_install_fresh")
        mod.run_universal_session_migration(
            source_selector=str(tgt_zen),
            target_selector=str(tgt_chr),
            target_explicit_passphrase=self.passphrase,
            conflict_policy="overwrite",
            dry_run=False,
        )
        c_ls1, _ = mod.read_arc_profile_local_storage(tgt_chr_def, use_cache=False)
        self.assertEqual(json.loads(c_ls1["https://discord.com"]["token"]), tok_2026_c)
        self.assertEqual(json.loads(c_ls1["https://discord.com"]["installation_id_v3"]), "chr_install_fresh")
        c_conn = sqlite3.connect(str(tgt_chr_def / "Network" / "Cookies"))
        c_names1 = {r[0] for r in c_conn.execute("SELECT name FROM cookies WHERE host_key LIKE '%discord%'").fetchall()}
        c_conn.close()
        self.assertIn("dbind", c_names1)

        # Upgrade Zen to `tok_2026_d` + `zen_dbind_d`, then migrate Zen -> Chromium: upgrades to `tok_2026_d` and strips `dbind` & `installation_id_v3`!
        zen_newer_kv = dict(zen_fresh_kv, token=json.dumps(tok_2026_d), tokens=json.dumps({uid_str: tok_2026_d}))
        mod.apply_local_storage_to_zen(
            zp_info,
            [([(spec_d, zen_newer_kv, now_us + 20_000_000)], mod.ProfileImportStats("z", "z", 0, "Default"))],
            conflict_policy="overwrite",
            source_engine="gecko",
            now_us=now_us + 20_000_000,
        )
        mod.run_universal_session_migration(
            source_selector=str(tgt_zen),
            target_selector=str(tgt_chr),
            target_explicit_passphrase=self.passphrase,
            conflict_policy="overwrite",
            dry_run=False,
        )
        c_ls2, _ = mod.read_arc_profile_local_storage(tgt_chr_def, use_cache=False)
        self.assertEqual(json.loads(c_ls2["https://discord.com"]["token"]), tok_2026_d)
        self.assertNotIn("installation_id_v3", c_ls2["https://discord.com"])
        c_conn = sqlite3.connect(str(tgt_chr_def / "Network" / "Cookies"))
        c_names2 = {r[0] for r in c_conn.execute("SELECT name FROM cookies WHERE host_key LIKE '%discord%'").fetchall()}
        c_conn.close()
        self.assertNotIn("dbind", c_names2)

        # 5. Same-engine Chromium -> Chromium preserves both `dbind` and `installation_id_v3`!
        same_chr_tgt = self.root / "SameEngineChrV027"
        (same_chr_tgt / "Default" / "Network").mkdir(parents=True, exist_ok=True)
        (same_chr_tgt / "Default" / "Preferences").write_text('{"profile":{"name":"Default"}}', encoding="utf-8")
        mod.run_universal_session_migration(
            source_selector=str(src_arc),
            target_selector=str(same_chr_tgt),
            explicit_passphrase=self.passphrase,
            target_explicit_passphrase=self.passphrase,
            conflict_policy="overwrite",
            dry_run=False,
        )
        same_ls, _ = mod.read_arc_profile_local_storage(same_chr_tgt / "Default", use_cache=False)
        self.assertEqual(json.loads(same_ls["https://discord.com"]["installation_id_v3"]), "arc_install_2")
        sc_conn = sqlite3.connect(str(same_chr_tgt / "Default" / "Network" / "Cookies"))
        sc_names = {r[0] for r in sc_conn.execute("SELECT name FROM cookies WHERE host_key LIKE '%discord%'").fetchall()}
        sc_conn.close()
        self.assertIn("dbind", sc_names)

    def test_16_v028_gui_switching_loading_states_race_guards_and_action_feedback(self) -> None:
        import re
        import subprocess
        import unittest.mock

        rendered = mod.GUI_TEMPLATE.replace("__CSRF_TOKEN__", json.dumps("tok-v028")).replace("__TOOL_VERSION__", mod.TOOL_VERSION)
        # Zero CSS gradients and zero emojis invariant
        self.assertNotIn("linear-gradient", rendered)
        self.assertNotIn("radial-gradient", rendered)
        self.assertEqual(re.findall(r"[\U0001F300-\U0001FAFF\u2600-\u27BF]", rendered), [])
        for req_id in (
            "zenStatusSpinner",
            "refreshBtnLabel",
            "inspectorPanel",
            "catalogLoadingBar",
            "catalogLoadingText",
            "spinBundle",
            "loadBundleBtnLabel",
            "spinOpenTgt",
            "openTargetBtnLabel",
            "spinRb",
            "btnRollbackLabel",
            "spinExp",
            "btnExportLabel",
            "btnDryRunLabel",
        ):
            self.assertIn(f'id="{req_id}"', rendered)

        # Verify server-side /api/scan clears running cache by default and full runtime caches on force_refresh=True
        srv, tok = mod.create_gui_http_server(arc_path=str(self.arc_root), zen_path=str(self.zen_root), port=0)
        th = threading.Thread(target=srv.serve_forever, daemon=True)
        th.start()
        try:
            u = f"http://127.0.0.1:{srv.server_address[1]}"
            with unittest.mock.patch.object(mod, "clear_runtime_caches", wraps=mod.clear_runtime_caches) as spy_clear:
                r1 = urllib.request.Request(
                    u + "/api/scan",
                    data=json.dumps({"force_refresh": False}).encode("utf-8"),
                    headers={"Content-Type": "application/json", "X-C2F-Token": tok},
                    method="POST",
                )
                urllib.request.urlopen(r1, timeout=5).read()
                self.assertTrue(any(c.kwargs.get("running_only") is True for c in spy_clear.call_args_list))

                spy_clear.reset_mock()
                r2 = urllib.request.Request(
                    u + "/api/scan",
                    data=json.dumps({"force_refresh": True}).encode("utf-8"),
                    headers={"Content-Type": "application/json", "X-C2F-Token": tok},
                    method="POST",
                )
                urllib.request.urlopen(r2, timeout=5).read()
                self.assertTrue(any(c.kwargs.get("running_only") is False for c in spy_clear.call_args_list))
        finally:
            srv.shutdown()
            srv.server_close()

        # Execute real GUI script in macOS JavaScriptCore with controlled async fetch Promises
        jsc_bin = Path("/System/Library/Frameworks/JavaScriptCore.framework/Versions/Current/Helpers/jsc")
        if not jsc_bin.is_file():
            return

        scripts = re.findall(r"<script\b[^>]*>(.*?)</script>", rendered, flags=re.S | re.I)
        main_js = scripts[-1]
        id_tags = re.findall(r"<([a-zA-Z0-9]+)\b[^>]*\bid=\"([^\"]+)\"[^>]*>", rendered)

        harness_js = f"""
const __ID_TAGS__ = {json.dumps(id_tags)};
function makeClassList() {{
  const set = new Set();
  return {{
    add: function() {{ for (let i = 0; i < arguments.length; i++) set.add(String(arguments[i])); }},
    remove: function() {{ for (let i = 0; i < arguments.length; i++) set.delete(String(arguments[i])); }},
    toggle: function(cls, force) {{
      const has = set.has(cls);
      const next = (force === undefined) ? !has : Boolean(force);
      if (next) set.add(cls); else set.delete(cls);
      return next;
    }},
    contains: function(cls) {{ return set.has(cls); }},
    _resetFrom: function(s) {{
      set.clear();
      String(s || "").split(/\\s+/).filter(Boolean).forEach(function(c) {{ set.add(c); }});
    }}
  }};
}}

const __ALL_ELS__ = [];
const __BY_ID__ = Object.create(null);

function makeEl(tag, id) {{
  const listeners = Object.create(null);
  const attrs = Object.create(null);
  const cl = makeClassList();
  const el = {{
    tagName: String(tag || "DIV").toUpperCase(),
    id: id || "",
    hidden: false,
    disabled: false,
    checked: true,
    textContent: "",
    title: "",
    dataset: Object.create(null),
    style: Object.create(null),
    children: [],
    classList: cl,
    _innerHTML: "",
    _value: "",
    _selected: false,
    set className(v) {{ cl._resetFrom(v); }},
    get className() {{ return ""; }},
    set innerHTML(v) {{
      this._innerHTML = String(v == null ? "" : v);
      this.children = [];
      if (this.tagName === "SELECT" && this._innerHTML.indexOf("<option") !== -1) {{
        const optRe = /<option([^>]*)>(.*?)<\\/option>/gi;
        let m;
        while ((m = optRe.exec(this._innerHTML)) !== null) {{
          const o = makeEl("OPTION", "");
          const vm = /value="([^"]*)"/.exec(m[1]);
          o._value = vm ? vm[1] : "";
          o.disabled = /\\bdisabled\\b/.test(m[1]);
          o.selected = /\\bselected\\b/.test(m[1]);
          o.textContent = m[2];
          this.children.push(o);
        }}
      }}
      const cbMatch = /class="profCheck"\\s+value="([^"]*)"/.exec(this._innerHTML);
      if (cbMatch) {{
        const cb = makeEl("INPUT", "");
        cb.classList.add("profCheck");
        cb._value = cbMatch[1];
        cb.checked = /\\bchecked\\b/.test(this._innerHTML);
        this._profCb = cb;
        this.children.push(cb);
      }} else {{
        this._profCb = null;
      }}
    }},
    get innerHTML() {{ return this._innerHTML; }},
    appendChild: function(ch) {{ this.children.push(ch); return ch; }},
    remove: function() {{}},
    click: function() {{ this.dispatchEvent({{ type: "click", target: this }}); }},
    focus: function() {{}},
    blur: function() {{}},
    scrollIntoView: function() {{}},
    setAttribute: function(k, v) {{ attrs[k] = String(v); }},
    getAttribute: function(k) {{ return Object.prototype.hasOwnProperty.call(attrs, k) ? attrs[k] : null; }},
    addEventListener: function(type, fn) {{
      if (!listeners[type]) listeners[type] = [];
      listeners[type].push(fn);
    }},
    dispatchEvent: function(ev) {{
      const e = ev || {{}};
      if (!e.target) e.target = this;
      if (!e.stopPropagation) e.stopPropagation = function() {{}};
      if (!e.preventDefault) e.preventDefault = function() {{}};
      const arr = listeners[e.type] || [];
      for (let i = 0; i < arr.length; i++) arr[i].call(this, e);
    }},
    querySelector: function(sel) {{
      if (sel === "input" && this._profCb) return this._profCb;
      if (sel === ".profCheck") {{
        for (let i = 0; i < this.children.length; i++) {{
          if (this.children[i]._profCb) return this.children[i]._profCb;
        }}
      }}
      return null;
    }},
    closest: function() {{ return null; }},
    get options() {{
      if (this.tagName !== "SELECT") return undefined;
      const out = [];
      function walk(node) {{
        for (let i = 0; i < node.children.length; i++) {{
          const c = node.children[i];
          if (c.tagName === "OPTION") out.push(c);
          else if (c.children && c.children.length) walk(c);
        }}
      }}
      walk(this);
      return out;
    }},
    get selectedIndex() {{
      if (this.tagName !== "SELECT") return -1;
      const opts = this.options;
      for (let i = 0; i < opts.length; i++) if (opts[i].selected) return i;
      return opts.length ? 0 : -1;
    }},
    get value() {{
      if (this.tagName === "SELECT") {{
        const opts = this.options;
        const idx = this.selectedIndex;
        return (idx >= 0 && opts[idx]) ? opts[idx].value : this._value;
      }}
      return this._value;
    }},
    set value(v) {{
      const sv = String(v == null ? "" : v);
      this._value = sv;
      if (this.tagName === "SELECT") {{
        const opts = this.options;
        for (let i = 0; i < opts.length; i++) opts[i].selected = (opts[i].value === sv);
      }}
    }}
  }};
  __ALL_ELS__.push(el);
  if (id) __BY_ID__[id] = el;
  return el;
}}

__ID_TAGS__.forEach(function(pair) {{
  const el = makeEl(pair[0], pair[1]);
  if (pair[1] === "siteSort" || pair[1] === "extSort") el._value = "recommended";
  if (pair[1] === "conflictPolicy") el._value = "overwrite";
  if (pair[1] === "siteSearch" || pair[1] === "extSearch") el._value = "";
  if (["noticeBar", "clearBundleBtn", "mappingDrawer", "extFilterTabs", "installMissingExtWrap", "catalogLoadingBar", "extsInspectorWrap", "reportPanel", "openExtGuideBtn", "openTargetBtn", "spinDry", "spinImp", "spinExp", "spinRb", "spinOpenTgt", "spinBundle", "zenStatusSpinner"].indexOf(pair[1]) !== -1) {{
    el.hidden = true;
  }}
}});

const docEl = makeEl("HTML", "");
docEl.setAttribute("data-theme", "light");
const docBody = makeEl("BODY", "");

const document = {{
  documentElement: docEl,
  body: docBody,
  activeElement: docBody,
  createElement: function(tag) {{ return makeEl(tag, ""); }},
  getElementById: function(id) {{
    if (!__BY_ID__[id]) throw new Error("Missing element #" + id);
    return __BY_ID__[id];
  }},
  querySelectorAll: function(sel) {{
    if (sel === ".profCheck" || sel === ".profCheck:checked") {{
      const strip = __BY_ID__["profilesStrip"];
      const cbs = [];
      if (strip) {{
        strip.children.forEach(function(lbl) {{
          if (lbl._profCb && (sel === ".profCheck" || lbl._profCb.checked)) cbs.push(lbl._profCb);
        }});
      }}
      return cbs;
    }}
    return [];
  }},
  addEventListener: function() {{}}
}};

const __PENDING_REQS__ = [];
function fetch(path, init) {{
  const body = init && init.body ? JSON.parse(init.body) : {{}};
  return new Promise(function(resolve, reject) {{
    __PENDING_REQS__.push({{
      path: path,
      body: body,
      resolveJson: function(obj, status) {{
        const st = status || 200;
        resolve({{ ok: st >= 200 && st < 300, status: st, text: function() {{ return Promise.resolve(JSON.stringify(obj)); }} }});
      }},
      rejectErr: function(msg) {{ reject(new Error(msg)); }}
    }});
  }});
}}

const __LS_MAP__ = {{ "bs_workbench_prefs_v1": '{{"ui_mode":"geek"}}' }};
const localStorage = {{
  getItem: function(k) {{ return Object.prototype.hasOwnProperty.call(__LS_MAP__, k) ? __LS_MAP__[k] : null; }},
  setItem: function(k, v) {{ __LS_MAP__[k] = String(v); }},
  removeItem: function(k) {{ delete __LS_MAP__[k]; }}
}};
const sessionStorage = {{ getItem: function() {{ return null; }}, setItem: function() {{}}, removeItem: function() {{}} }};
const navigator = {{ userAgentData: {{ brands: [] }} }};
const URL = {{ createObjectURL: function() {{ return "blob:test"; }}, revokeObjectURL: function() {{}} }};
function Blob(parts) {{ this.parts = parts; }}
function TextDecoder() {{}}
TextDecoder.prototype.decode = function(u8) {{
  let s = "";
  for (let i = 0; i < u8.length; i++) s += String.fromCharCode(u8[i]);
  return s;
}};
let __LAST_FILE_READER__ = null;
function FileReader() {{ __LAST_FILE_READER__ = this; }}
FileReader.prototype.readAsArrayBuffer = function(f) {{ this._file = f; }};

const window = {{
  __ARC2ZEN_PREVIEW_DATA__: null,
  location: {{ search: "", pathname: "/", hash: "" }},
  history: {{ replaceState: function() {{}} }},
  innerWidth: 1440,
  innerHeight: 900,
  confirm: function() {{ return true; }},
  prompt: function() {{ return "secret-pass"; }},
  open: function() {{}}
}};
function setTimeout(fn) {{ return 1; }}
function clearTimeout() {{}}
function assert(cond, msg) {{ if (!cond) throw new Error("ASSERT_FAIL: " + msg); }}
function drainReq(expectedPath) {{
  for (let i = 0; i < __PENDING_REQS__.length; i++) {{
    if (__PENDING_REQS__[i].path === expectedPath) return __PENDING_REQS__.splice(i, 1)[0];
  }}
  throw new Error("Expected pending request " + expectedPath + ", found: " + JSON.stringify(__PENDING_REQS__.map(function(r) {{ return r.path; }})));
}}

{main_js}

(async function runTests() {{
  function tick() {{ return new Promise(function(r) {{ Promise.resolve().then(function() {{ Promise.resolve().then(r); }}); }}); }}

  // 1. Initial boot loading state MUST be active immediately before /api/scan resolves
  assert(!document.getElementById("catalogLoadingBar").hidden, "boot catalogLoadingBar visible");
  assert(document.getElementById("inspectorPanel").classList.contains("is-catalog-loading"), "boot inspector loading class");
  assert(!document.getElementById("zenStatusSpinner").hidden, "boot status spinner visible");
  assert(document.getElementById("zenStatusDot").hidden, "boot status dot hidden");
  assert(document.getElementById("zenStatusBadge").classList.contains("is-updating"), "boot badge is-updating");
  assert(!document.getElementById("wizLoadingBar").hidden, "boot wizLoadingBar visible during passive read");
  assert(!document.getElementById("refreshBtn").classList.contains("is-loading"), "boot passive read must NOT spin refreshBtn");
  assert(document.getElementById("refreshBtn").disabled, "boot passive read disables refreshBtn");
  assert(document.getElementById("refreshBtnLabel").textContent === "刷新", "boot passive read keeps refreshBtnLabel as 刷新");
  assert(document.getElementById("btnImport").disabled, "boot btnImport locked");

  const browsersList = [
    {{ id: "arc", name: "Arc", engine: "chromium" }},
    {{ id: "chrome", name: "Google Chrome", engine: "chromium" }},
    {{ id: "helium", name: "Helium", engine: "chromium" }},
    {{ id: "zen", name: "Zen Browser", engine: "gecko" }},
    {{ id: "firefox", name: "Mozilla Firefox", engine: "gecko" }}
  ];
  const bootScan = drainReq("/api/scan");
  bootScan.resolveJson({{
    viewer_browser_id: "zen",
    source_browsers: browsersList,
    target_browsers: browsersList,
    selected_source_id: "arc",
    selected_source_name: "Arc",
    selected_target_id: "zen",
    selected_target_name: "Zen Browser",
    selected_zen_path: "/zp/main",
    zen_running: true,
    zen_profiles: [{{ name: "Default", path: "/zp/main", schema_version: 16, running: true }}],
    rows: [
      {{ dir_name: "Default", display_name: "Default", spaces: ["Home"], total_rows: 10, encrypted_rows: 10, ls_origins_count: 2, ls_keys_count: 5, user_context_id: 0, container_name: "Default", match_reason: "default", needs_creation: false }},
      {{ dir_name: "Profile 1", display_name: "Work", spaces: ["Work"], total_rows: 6, encrypted_rows: 6, ls_origins_count: 1, ls_keys_count: 3, user_context_id: 2, container_name: "Work", match_reason: "space", needs_creation: false }}
    ]
  }});
  await tick();

  // Between /api/scan and /api/sites + /api/extensions, loading state MUST remain active (no flicker!) while browser route controls stay unlocked!
  assert(!document.getElementById("catalogLoadingBar").hidden, "mid-boot catalogLoadingBar still visible");
  assert(document.getElementById("catalogLoadingText").textContent.indexOf("Arc → Zen Browser") !== -1, "mid-boot text names Arc -> Zen Browser");
  assert(document.getElementById("btnImport").disabled, "mid-boot btnImport still locked");
  assert(!document.getElementById("sourceBrowser").disabled && !document.getElementById("targetBrowser").disabled && !document.getElementById("swapBrowsersBtn").disabled, "browser route selectors & swap stay unlocked while reading");

  drainReq("/api/sites").resolveJson({{
    sites: [{{ base_domain: "github.com", has_auth_signal: true, is_tracker_domain: false, persistent_count: 3, session_count: 0, non_waf_unpart_persistent_count: 3, ls_key_count: 1, zen_existing_count: 0, zen_ls_key_count: 0 }}]
  }});
  drainReq("/api/extensions").resolveJson({{
    extensions: [{{ ext_key: "vm", name: "Violentmonkey", can_migrate: true, enabled: true, has_config: true, storage_local_count: 4, target_installed: false, install_mode: "amo", install_label: "AMO 直装" }}]
  }});
  await tick();
  await tick();

  // Boot complete: loading state cleared, status badge & import button ready
  assert(document.getElementById("catalogLoadingBar").hidden, "post-boot catalogLoadingBar hidden");
  assert(!document.getElementById("inspectorPanel").classList.contains("is-catalog-loading"), "post-boot inspector unlocked");
  assert(document.getElementById("zenStatusSpinner").hidden, "post-boot spinner hidden");
  assert(!document.getElementById("zenStatusDot").hidden, "post-boot dot visible");
  assert(document.getElementById("zenStatusText").textContent.indexOf("Zen Browser 运行中") !== -1, "post-boot status text");
  assert(document.getElementById("refreshBtnLabel").textContent === "刷新", "post-boot refresh label");
  assert(!document.getElementById("btnImport").disabled, "post-boot btnImport enabled");

  // 2. Race test + optimistic collision swap on switching sourceBrowser ("zen") followed immediately by ("helium")
  document.getElementById("reportPanel").hidden = false;
  document.getElementById("btnRollback").click(); // arm rollback
  assert(rollbackArmed === true, "rollback armed before switch");

  const srcSel = document.getElementById("sourceBrowser");
  srcSel.value = "zen"; // collides with target "zen" -> target must optimistically flip to "arc"!
  srcSel.dispatchEvent({{ type: "change", target: srcSel }});

  assert(document.getElementById("targetBrowser").value === "arc", "collision optimistically flipped targetBrowser to arc");
  assert(document.getElementById("reportPanel").hidden === true, "stale reportPanel dismissed on browser switch");
  assert(rollbackArmed === false, "armed rollback disarmed on browser switch");
  assert(!document.getElementById("catalogLoadingBar").hidden, "switch loading bar immediately visible");
  assert(document.getElementById("catalogLoadingText").textContent.indexOf("Zen Browser → Arc") !== -1, "switch loading text shows Zen Browser -> Arc");
  assert(document.getElementById("btnImport").disabled, "btnImport disabled during switch");
  assert(document.getElementById("zenProfile").options[0].textContent.indexOf("正在读取目标配置") !== -1, "target profile placeholder updated immediately");

  // Resolve scan #1 ("zen -> arc") so sites #1 & exts #1 launch, then BEFORE they finish, switch source to "helium"!
  drainReq("/api/scan").resolveJson({{
    viewer_browser_id: "zen",
    source_browsers: browsersList,
    target_browsers: browsersList,
    selected_source_id: "zen",
    selected_source_name: "Zen Browser",
    selected_target_id: "arc",
    selected_target_name: "Arc",
    selected_zen_path: "/arc/Default",
    zen_running: false,
    zen_profiles: [{{ name: "Default", path: "/arc/Default", schema_version: 24, running: false }}],
    rows: [{{ dir_name: "Default", display_name: "ZenDefault", spaces: [], total_rows: 5, encrypted_rows: 0, ls_origins_count: 0, ls_keys_count: 0, user_context_id: 0, container_name: "Default", match_reason: "m", needs_creation: false }}]
  }});
  await tick();
  const staleSites1 = drainReq("/api/sites");
  const staleExts1 = drainReq("/api/extensions");

  // User immediately switches sourceBrowser to "helium" AND targetBrowser to "firefox" in quick succession!
  srcSel.value = "helium";
  srcSel.dispatchEvent({{ type: "change", target: srcSel }});
  const tgtSel = document.getElementById("targetBrowser");
  tgtSel.value = "firefox";
  tgtSel.dispatchEvent({{ type: "change", target: tgtSel }});

  const abandonedScan2 = drainReq("/api/scan");
  const activeScan3 = drainReq("/api/scan");
  assert(activeScan3.body.source_browser === "helium" && activeScan3.body.target_browser === "firefox", "rapid source+target change preserved both helium and firefox");

  // Stale responses from #1 and #2 arrive NOW while #3 is still pending!
  staleSites1.resolveJson({{ sites: [{{ base_domain: "stale-zen.example", has_auth_signal: true, is_tracker_domain: false, non_waf_unpart_persistent_count: 5 }}] }});
  staleExts1.resolveJson({{ extensions: [] }});
  abandonedScan2.resolveJson({{ selected_source_id: "helium", selected_target_id: "arc", source_browsers: browsersList, target_browsers: browsersList, zen_profiles: [], rows: [] }});
  await tick();
  await tick();

  // Loading state MUST still be active for #3, and stale-zen.example MUST NOT be accepted!
  assert(!document.getElementById("catalogLoadingBar").hidden, "loading bar still active after stale responses resolved");
  assert(!allSites.some(function(s) {{ return s.base_domain === "stale-zen.example"; }}), "stale sites response rejected");

  activeScan3.resolveJson({{
    viewer_browser_id: "zen",
    source_browsers: browsersList,
    target_browsers: browsersList,
    selected_source_id: "helium",
    selected_source_name: "Helium",
    selected_target_id: "firefox",
    selected_target_name: "Mozilla Firefox",
    selected_zen_path: "/ff/default",
    zen_running: false,
    zen_profiles: [{{ name: "default-release", path: "/ff/default", schema_version: 16, running: false }}],
    rows: [{{ dir_name: "Default", display_name: "HeliumMain", spaces: [], total_rows: 8, encrypted_rows: 8, ls_origins_count: 1, ls_keys_count: 2, user_context_id: 0, container_name: "Default", match_reason: "m", needs_creation: false }}]
  }});
  await tick();
  drainReq("/api/sites").resolveJson({{
    sites: [{{ base_domain: "helium-live.example", has_auth_signal: true, is_tracker_domain: false, non_waf_unpart_persistent_count: 4, ls_key_count: 2, zen_existing_count: 0, zen_ls_key_count: 0 }}]
  }});
  drainReq("/api/extensions").resolveJson({{ extensions: [] }});
  await tick();
  await tick();

  assert(document.getElementById("catalogLoadingBar").hidden, "helium->firefox loading finished");
  assert(allSites.length === 1 && allSites[0].base_domain === "helium-live.example", "helium sites rendered");
  assert(document.getElementById("zenStatusText").textContent === "Mozilla Firefox 已关闭", "firefox status updated");

  // 3. Swap button optimistically swaps dropdowns & activates loading state
  document.getElementById("swapBrowsersBtn").click();
  assert(document.getElementById("sourceBrowser").value === "firefox", "swap optimistically set sourceBrowser=firefox");
  assert(document.getElementById("targetBrowser").value === "helium", "swap optimistically set targetBrowser=helium");
  assert(!document.getElementById("catalogLoadingBar").hidden, "swap activated catalogLoadingBar");

  // Simulate scan failure on swap -> MUST clear previous browser's stale rows and reset counts to 0!
  drainReq("/api/scan").rejectErr("读取 Firefox Profile 失败");
  await tick();
  await tick();
  assert(document.getElementById("catalogLoadingBar").hidden, "swap error cleared loading bar");
  assert(allSites.length === 0, "swap error cleared stale allSites");
  assert(document.getElementById("cnt-all").textContent === "0", "swap error reset cnt-all to 0");
  assert(document.getElementById("zenStatusText").textContent === "检测失败", "swap error set status badge");

  // 4. Refresh button sends force_refresh=true, owns the single Refreshing spinner, and recovers state
  document.getElementById("refreshBtn").click();
  assert(document.getElementById("refreshBtn").classList.contains("is-loading"), "manual refreshBtn spins is-loading");
  assert(document.getElementById("refreshBtnLabel").textContent === "刷新中…", "manual refreshBtn shows 刷新中…");
  assert(document.getElementById("wizLoadingBar").hidden, "manual refresh hides wizLoadingBar to prevent dual spinner collision");
  const refScan = drainReq("/api/scan");
  assert(refScan.body.force_refresh === true, "refreshBtn sent force_refresh=true");
  refScan.resolveJson({{
    viewer_browser_id: "zen",
    source_browsers: browsersList,
    target_browsers: browsersList,
    selected_source_id: "helium",
    selected_source_name: "Helium",
    selected_target_id: "firefox",
    selected_target_name: "Mozilla Firefox",
    selected_zen_path: "/ff/default",
    zen_running: false,
    zen_profiles: [{{ name: "default-release", path: "/ff/default", schema_version: 16, running: false }}],
    rows: [{{ dir_name: "Default", display_name: "HeliumMain", spaces: [], total_rows: 8, encrypted_rows: 8, ls_origins_count: 1, ls_keys_count: 2, user_context_id: 0, container_name: "Default", match_reason: "m", needs_creation: false }}]
  }});
  await tick();
  assert(document.getElementById("catalogLoadingText").textContent.indexOf("正在刷新") !== -1 && document.getElementById("catalogLoadingText").textContent.indexOf("正在读取") === -1, "manual refresh phase 2 keeps unified 正在刷新 verb");
  assert(document.getElementById("wizLoadingBar").hidden, "manual refresh phase 2 keeps wizLoadingBar hidden");
  drainReq("/api/sites").resolveJson({{
    sites: [{{ base_domain: "discord.com", has_auth_signal: true, is_tracker_domain: false, non_waf_unpart_persistent_count: 2, ls_key_count: 3, zen_existing_count: 0, zen_ls_key_count: 0 }}]
  }});
  drainReq("/api/extensions").resolveJson({{ extensions: [] }});
  await tick();
  await tick();
  await tick();
  assert(!document.getElementById("refreshBtn").classList.contains("is-loading"), "manual refreshBtn stops spinning");
  assert(document.getElementById("refreshBtnLabel").textContent === "已刷新", "manual refreshBtn shows 已刷新 confirmation");
  selectedDomains.add("discord.com");
  renderSitesTable();

  // 5. Profile checkbox toggle: unchecking all shows dedicated source-profile hint; re-checking reloads catalog
  const profCbs = document.querySelectorAll(".profCheck");
  assert(profCbs.length === 1, "one profCheck present");
  profCbs[0].checked = false;
  profCbs[0].dispatchEvent({{ type: "change", target: profCbs[0] }});
  await tick();
  assert(document.getElementById("sitesBody").innerHTML.indexOf("请至少勾选上方一个「来源配置」") !== -1, "unchecked all profiles shows explicit hint");
  profCbs[0].checked = true;
  profCbs[0].dispatchEvent({{ type: "change", target: profCbs[0] }});
  assert(!document.getElementById("catalogLoadingBar").hidden, "profCheck toggle showed loading bar");
  assert(!profCbs[0].disabled, "profCheck stays interactive during profile filter reload");
  assert(document.getElementById("btnImport").disabled, "btnImport locked during profile reload");
  drainReq("/api/sites").resolveJson({{
    sites: [{{ base_domain: "discord.com", has_auth_signal: true, is_tracker_domain: false, non_waf_unpart_persistent_count: 2, ls_key_count: 3, zen_existing_count: 0, zen_ls_key_count: 0 }}]
  }});
  drainReq("/api/extensions").resolveJson({{ extensions: [] }});
  await tick();
  await tick();
  assert(document.getElementById("catalogLoadingBar").hidden, "profCheck reload finished");

  // 6. Export, Rollback, OpenTarget & Encrypted Bundle Load spinners and active labels
  document.getElementById("btnExport").click();
  assert(!document.getElementById("spinExp").hidden, "export spinner visible");
  assert(document.getElementById("btnExportLabel").textContent === "正在导出…", "export active label");
  drainReq("/api/export").resolveJson({{ bundle: {{ format: "browser-sessions-bundle", profiles: [] }}, filename: "out.json" }});
  await tick();
  await tick();
  assert(document.getElementById("spinExp").hidden, "export spinner hidden after done");
  assert(document.getElementById("btnExportLabel").textContent === "导出所选 (.json)", "export label restored");

  document.getElementById("btnRollback").click();
  assert(document.getElementById("btnRollbackLabel").textContent === "再次点击确认回滚", "rollback armed label");
  document.getElementById("btnRollback").click();
  assert(!document.getElementById("spinRb").hidden, "rollback spinner visible");
  assert(document.getElementById("btnRollbackLabel").textContent === "正在回滚…", "rollback active label");
  drainReq("/api/rollback").resolveJson({{ restored_from: "/tmp/backup-1", target_relaunched: false }});
  await tick();
  drainReq("/api/scan").resolveJson({{
    viewer_browser_id: "zen", source_browsers: browsersList, target_browsers: browsersList,
    selected_source_id: "helium", selected_source_name: "Helium",
    selected_target_id: "firefox", selected_target_name: "Mozilla Firefox",
    selected_zen_path: "/ff/default", zen_running: false,
    zen_profiles: [{{ name: "default-release", path: "/ff/default", schema_version: 16, running: false }}],
    rows: [{{ dir_name: "Default", display_name: "HeliumMain", spaces: [], total_rows: 8, encrypted_rows: 8, ls_origins_count: 1, ls_keys_count: 2, user_context_id: 0, container_name: "Default", match_reason: "m", needs_creation: false }}]
  }});
  await tick();
  drainReq("/api/sites").resolveJson({{ sites: [] }});
  drainReq("/api/extensions").resolveJson({{ extensions: [] }});
  await tick();
  await tick();
  assert(document.getElementById("spinRb").hidden, "rollback spinner hidden after done");
  assert(document.getElementById("btnRollbackLabel").textContent === "回滚上次备份", "rollback label restored");

  // Encrypted .psb bundle load spinner + /api/decode_bundle + refreshAll
  const bInput = document.getElementById("bundleFileInput");
  bInput.dispatchEvent({{ type: "change", target: {{ files: [{{ name: "vault.psb" }}], value: "vault.psb" }} }});
  assert(!document.getElementById("spinBundle").hidden, "bundle spinner visible on file select");
  assert(document.getElementById("loadBundleBtnLabel").textContent === "正在加载…", "bundle active label");
  __LAST_FILE_READER__.result = new Uint8Array([0x50, 0x53, 0x42, 0x45, 0x31, 0x00, 0x01, 0x02]).buffer;
  const loadProm = __LAST_FILE_READER__.onload();
  await tick();
  drainReq("/api/decode_bundle").resolveJson({{ bundle: {{ format: "browser-sessions-bundle", version: 1, profiles: [] }} }});
  await tick();
  drainReq("/api/scan").resolveJson({{
    viewer_browser_id: "zen", source_browsers: browsersList, target_browsers: browsersList,
    selected_source_id: "__bundle__", selected_source_name: "会话文件",
    selected_target_id: "firefox", selected_target_name: "Mozilla Firefox",
    selected_zen_path: "/ff/default", zen_running: false,
    zen_profiles: [{{ name: "default-release", path: "/ff/default", schema_version: 16, running: false }}],
    rows: []
  }});
  await tick();
  await loadProm;
  assert(document.getElementById("spinBundle").hidden, "bundle spinner hidden after load");
  assert(document.getElementById("loadBundleBtnLabel").textContent === "加载会话文件…", "bundle label restored");

  print("JSC_V028_STATE_MACHINE_OK");
}})().catch(function(e) {{
  print("JSC_V028_ERROR: " + (e && e.stack ? e.stack : e));
  throw e;
}});
"""
        jsc_run = subprocess.run(
            [str(jsc_bin), "-e", harness_js],
            capture_output=True,
            text=True,
            timeout=15,
        )
        self.assertEqual(jsc_run.returncode, 0, f"JSC v0.2.8 harness failed: {jsc_run.stdout}\\n{jsc_run.stderr}")
        self.assertIn("JSC_V028_STATE_MACHINE_OK", jsc_run.stdout)

    def test_17_v029_local_storage_browser_route_persistence_and_uninstalled_fallback(self) -> None:
        import os
        import re
        import subprocess
        import unittest.mock

        # 1. Server-side /api/scan honors remembered source+target (even overriding viewer_browser_id)
        #    and gracefully heals if either remembered browser was later uninstalled.
        fake_home = self.root / "fake_home_v029"
        arc_def = fake_home / "Library" / "Application Support" / "Arc" / "User Data" / "Default"
        (arc_def / "Network").mkdir(parents=True, exist_ok=True)
        (arc_def / "Preferences").write_text('{"profile":{"name":"Default"}}', encoding="utf-8")
        arc_db = sqlite3.connect(str(arc_def / "Network" / "Cookies"))
        arc_db.execute("CREATE TABLE meta (key TEXT PRIMARY KEY, value TEXT)")
        arc_db.execute("INSERT INTO meta VALUES ('version', '24')")
        arc_db.execute(
            "CREATE TABLE cookies (creation_utc INTEGER, host_key TEXT, top_frame_site_key TEXT, name TEXT, value TEXT, "
            "encrypted_value BLOB, path TEXT, expires_utc INTEGER, is_secure INTEGER, is_httponly INTEGER, last_access_utc INTEGER, "
            "has_expires INTEGER, is_persistent INTEGER, priority INTEGER, samesite INTEGER, source_scheme INTEGER, source_port INTEGER, last_update_utc INTEGER)"
        )
        arc_db.commit()
        arc_db.close()

        hel_def = fake_home / "Library" / "Application Support" / "net.imput.helium" / "Default"
        (hel_def / "Network").mkdir(parents=True, exist_ok=True)
        (hel_def / "Preferences").write_text('{"profile":{"name":"Default"}}', encoding="utf-8")
        hel_db = sqlite3.connect(str(hel_def / "Network" / "Cookies"))
        hel_db.execute("CREATE TABLE meta (key TEXT PRIMARY KEY, value TEXT)")
        hel_db.execute("INSERT INTO meta VALUES ('version', '24')")
        hel_db.execute(
            "CREATE TABLE cookies (creation_utc INTEGER, host_key TEXT, top_frame_site_key TEXT, name TEXT, value TEXT, "
            "encrypted_value BLOB, path TEXT, expires_utc INTEGER, is_secure INTEGER, is_httponly INTEGER, last_access_utc INTEGER, "
            "has_expires INTEGER, is_persistent INTEGER, priority INTEGER, samesite INTEGER, source_scheme INTEGER, source_port INTEGER, last_update_utc INTEGER)"
        )
        now_cr = (int(time.time()) + 11_644_473_600) * 1_000_000
        for idx in range(5):
            hel_db.execute(
                "INSERT INTO cookies VALUES (?,?,?,?,?,?,?,?,1,1,?,1,1,1,0,2,443,?)",
                (now_cr + idx, f".s{idx}.example", "", "session_token", "v", b"", "/", now_cr + 86400_000_000, now_cr, now_cr),
            )
        hel_db.commit()
        hel_db.close()

        zen_base = fake_home / "Library" / "Application Support" / "zen"
        zp = zen_base / "Profiles" / "p1.default"
        zp.mkdir(parents=True, exist_ok=True)
        (zen_base / "profiles.ini").write_text(
            "[Profile0]\nName=Default\nIsRelative=1\nPath=Profiles/p1.default\nDefault=1\n",
            encoding="utf-8",
        )

        with unittest.mock.patch.dict(os.environ, {"HOME": str(fake_home)}), \
             unittest.mock.patch.object(mod, "_snapshot_running_browser_ids", return_value={"zen"}), \
             unittest.mock.patch.object(mod, "_detect_system_default_browser_id", return_value="zen"), \
             unittest.mock.patch.object(mod, "_detect_http_request_browser_id", return_value="zen"):
            mod.clear_runtime_caches(running_only=False)
            srv, tok = mod.create_gui_http_server(port=0)
            th = threading.Thread(target=srv.serve_forever, daemon=True)
            th.start()
            try:
                u = f"http://127.0.0.1:{srv.server_address[1]}"

                def _post_scan(payload: dict) -> dict:
                    req = urllib.request.Request(
                        u + "/api/scan",
                        data=json.dumps(payload).encode("utf-8"),
                        headers={"Content-Type": "application/json", "X-C2F-Token": tok},
                        method="POST",
                    )
                    return json.loads(urllib.request.urlopen(req, timeout=5).read().decode("utf-8"))

                # First visit (no remembered route): defaults to helium -> zen (viewer)
                sc_def = _post_scan({})
                self.assertEqual(sc_def["selected_source_id"], "helium")
                self.assertEqual(sc_def["selected_target_id"], "zen")

                # Remembered route where current viewer ("zen") was chosen as SOURCE and "arc" as TARGET
                sc_rem = _post_scan({"source_browser": "zen", "target_browser": "arc"})
                self.assertEqual(sc_rem["selected_source_id"], "zen")
                self.assertEqual(sc_rem["selected_target_id"], "arc")

                # Remembered source ("firefox") was uninstalled, remembered target ("arc") still installed
                sc_uninst_src = _post_scan({"source_browser": "firefox", "target_browser": "arc"})
                self.assertEqual(sc_uninst_src["selected_target_id"], "arc")
                self.assertIn(sc_uninst_src["selected_source_id"], ("helium", "zen"))

                # Remembered target ("firefox") was uninstalled, remembered source ("arc") still installed
                sc_uninst_tgt = _post_scan({"source_browser": "arc", "target_browser": "firefox"})
                self.assertEqual(sc_uninst_tgt["selected_source_id"], "arc")
                self.assertEqual(sc_uninst_tgt["selected_target_id"], "zen")
            finally:
                srv.shutdown()
                srv.server_close()

        # 2. Frontend JavaScriptCore verification across simulated page refreshes and isolated browsers
        jsc_bin = Path("/System/Library/Frameworks/JavaScriptCore.framework/Versions/Current/Helpers/jsc")
        if not jsc_bin.is_file():
            return

        rendered = mod.GUI_TEMPLATE.replace("__CSRF_TOKEN__", json.dumps("tok-v029")).replace("__TOOL_VERSION__", mod.TOOL_VERSION)
        scripts = re.findall(r"<script\b[^>]*>(.*?)</script>", rendered, flags=re.S | re.I)
        main_js = scripts[-1]
        id_tags = re.findall(r"<([a-zA-Z0-9]+)\b[^>]*\bid=\"([^\"]+)\"[^>]*>", rendered)

        harness_v029 = f"""
const __ID_TAGS__ = {json.dumps(id_tags)};
const __MAIN_JS__ = {json.dumps(main_js)};

function makeStorage() {{
  const map = Object.create(null);
  return {{
    getItem: function(k) {{ return Object.prototype.hasOwnProperty.call(map, k) ? map[k] : null; }},
    setItem: function(k, v) {{ map[String(k)] = String(v); }},
    removeItem: function(k) {{ delete map[String(k)]; }},
    _dump: function() {{ return JSON.parse(JSON.stringify(map)); }}
  }};
}}

function bootPageWithStorage(localStore) {{
  function makeClassList() {{
    const set = new Set();
    return {{
      add: function() {{ for (let i = 0; i < arguments.length; i++) set.add(String(arguments[i])); }},
      remove: function() {{ for (let i = 0; i < arguments.length; i++) set.delete(String(arguments[i])); }},
      toggle: function(cls, force) {{
        const has = set.has(cls);
        const next = (force === undefined) ? !has : Boolean(force);
        if (next) set.add(cls); else set.delete(cls);
        return next;
      }},
      contains: function(cls) {{ return set.has(cls); }},
      _resetFrom: function(s) {{
        set.clear();
        String(s || "").split(/\\s+/).filter(Boolean).forEach(function(c) {{ set.add(c); }});
      }}
    }};
  }}

  const byId = Object.create(null);
  function makeEl(tag, id) {{
    const listeners = Object.create(null);
    const attrs = Object.create(null);
    const cl = makeClassList();
    const el = {{
      tagName: String(tag || "DIV").toUpperCase(),
      id: id || "",
      hidden: false,
      disabled: false,
      checked: true,
      textContent: "",
      title: "",
      dataset: Object.create(null),
      style: Object.create(null),
      children: [],
      classList: cl,
      _innerHTML: "",
      _value: "",
      set className(v) {{ cl._resetFrom(v); }},
      get className() {{ return ""; }},
      set innerHTML(v) {{
        this._innerHTML = String(v == null ? "" : v);
        this.children = [];
        if (this.tagName === "SELECT" && this._innerHTML.indexOf("<option") !== -1) {{
          const optRe = /<option([^>]*)>(.*?)<\\/option>/gi;
          let m;
          while ((m = optRe.exec(this._innerHTML)) !== null) {{
            const o = makeEl("OPTION", "");
            const vm = /value="([^"]*)"/.exec(m[1]);
            o._value = vm ? vm[1] : "";
            o.disabled = /\\bdisabled\\b/.test(m[1]);
            o.selected = /\\bselected\\b/.test(m[1]);
            o.textContent = m[2];
            this.children.push(o);
          }}
        }}
        const cbMatch = /class="profCheck"\\s+value="([^"]*)"/.exec(this._innerHTML);
        if (cbMatch) {{
          const cb = makeEl("INPUT", "");
          cb.classList.add("profCheck");
          cb._value = cbMatch[1];
          cb.checked = /\\bchecked\\b/.test(this._innerHTML);
          this._profCb = cb;
          this.children.push(cb);
        }} else {{
          this._profCb = null;
        }}
      }},
      get innerHTML() {{ return this._innerHTML; }},
      appendChild: function(ch) {{ this.children.push(ch); return ch; }},
      remove: function() {{}},
      click: function() {{ this.dispatchEvent({{ type: "click", target: this }}); }},
      focus: function() {{}},
      blur: function() {{}},
      scrollIntoView: function() {{}},
      setAttribute: function(k, v) {{ attrs[k] = String(v); }},
      getAttribute: function(k) {{ return Object.prototype.hasOwnProperty.call(attrs, k) ? attrs[k] : null; }},
      addEventListener: function(type, fn) {{
        if (!listeners[type]) listeners[type] = [];
        listeners[type].push(fn);
      }},
      dispatchEvent: function(ev) {{
        const e = ev || {{}};
        if (!e.target) e.target = this;
        if (!e.stopPropagation) e.stopPropagation = function() {{}};
        if (!e.preventDefault) e.preventDefault = function() {{}};
        const arr = listeners[e.type] || [];
        for (let i = 0; i < arr.length; i++) arr[i].call(this, e);
      }},
      querySelector: function(sel) {{
        if (sel === "input" && this._profCb) return this._profCb;
        if (sel === ".profCheck") {{
          for (let i = 0; i < this.children.length; i++) {{
            if (this.children[i]._profCb) return this.children[i]._profCb;
          }}
        }}
        return null;
      }},
      closest: function() {{ return null; }},
      get options() {{
        if (this.tagName !== "SELECT") return undefined;
        const out = [];
        function walk(node) {{
          for (let i = 0; i < node.children.length; i++) {{
            const c = node.children[i];
            if (c.tagName === "OPTION") out.push(c);
            else if (c.children && c.children.length) walk(c);
          }}
        }}
        walk(this);
        return out;
      }},
      get selectedIndex() {{
        if (this.tagName !== "SELECT") return -1;
        const opts = this.options;
        for (let i = 0; i < opts.length; i++) if (opts[i].selected) return i;
        return opts.length ? 0 : -1;
      }},
      get value() {{
        if (this.tagName === "SELECT") {{
          const opts = this.options;
          const idx = this.selectedIndex;
          return (idx >= 0 && opts[idx]) ? opts[idx].value : this._value;
        }}
        return this._value;
      }},
      set value(v) {{
        const sv = String(v == null ? "" : v);
        this._value = sv;
        if (this.tagName === "SELECT") {{
          const opts = this.options;
          for (let i = 0; i < opts.length; i++) opts[i].selected = (opts[i].value === sv);
        }}
      }}
    }};
    if (id) byId[id] = el;
    return el;
  }}

  __ID_TAGS__.forEach(function(pair) {{
    const el = makeEl(pair[0], pair[1]);
    if (pair[1] === "sourceBrowser" || pair[1] === "targetBrowser" || pair[1] === "zenProfile") {{
      el.innerHTML = '<option value="">正在检测…</option>';
    }}
    if (pair[1] === "siteSort" || pair[1] === "extSort") el._value = "recommended";
    if (pair[1] === "conflictPolicy") el._value = "overwrite";
    if (pair[1] === "siteSearch" || pair[1] === "extSearch") el._value = "";
    if (["noticeBar", "clearBundleBtn", "mappingDrawer", "extFilterTabs", "installMissingExtWrap", "catalogLoadingBar", "extsInspectorWrap", "reportPanel", "openExtGuideBtn", "openTargetBtn", "spinDry", "spinImp", "spinExp", "spinRb", "spinOpenTgt", "spinBundle", "zenStatusSpinner"].indexOf(pair[1]) !== -1) {{
      el.hidden = true;
    }}
  }});

  const docEl = makeEl("HTML", "");
  docEl.setAttribute("data-theme", "light");
  const docBody = makeEl("BODY", "");
  const document = {{
    documentElement: docEl,
    body: docBody,
    activeElement: docBody,
    createElement: function(tag) {{ return makeEl(tag, ""); }},
    getElementById: function(id) {{
      if (!byId[id]) throw new Error("Missing #" + id);
      return byId[id];
    }},
    querySelectorAll: function(sel) {{
      if (sel === ".profCheck" || sel === ".profCheck:checked") {{
        const strip = byId["profilesStrip"];
        const cbs = [];
        if (strip) {{
          strip.children.forEach(function(lbl) {{
            if (lbl._profCb && (sel === ".profCheck" || lbl._profCb.checked)) cbs.push(lbl._profCb);
          }});
        }}
        return cbs;
      }}
      return [];
    }},
    addEventListener: function() {{}}
  }};

  const pendingReqs = [];
  function fetch(path, init) {{
    const body = init && init.body ? JSON.parse(init.body) : {{}};
    return new Promise(function(resolve, reject) {{
      pendingReqs.push({{
        path: path,
        body: body,
        resolveJson: function(obj, status) {{
          const st = status || 200;
          resolve({{ ok: st >= 200 && st < 300, status: st, text: function() {{ return Promise.resolve(JSON.stringify(obj)); }} }});
        }},
        rejectErr: function(msg) {{ reject(new Error(msg)); }}
      }});
    }});
  }}
  function drainReq(expectedPath) {{
    for (let i = 0; i < pendingReqs.length; i++) {{
      if (pendingReqs[i].path === expectedPath) return pendingReqs.splice(i, 1)[0];
    }}
    throw new Error("Expected " + expectedPath + ", found: " + JSON.stringify(pendingReqs.map(function(r) {{ return r.path; }})));
  }}

  const sessionStore = makeStorage();
  const navigator = {{ userAgentData: {{ brands: [] }} }};
  const window = {{
    __ARC2ZEN_PREVIEW_DATA__: null,
    location: {{ search: "", pathname: "/", hash: "" }},
    history: {{ replaceState: function() {{}} }},
    innerWidth: 1440,
    innerHeight: 900,
    confirm: function() {{ return true; }},
    prompt: function() {{ return "pw"; }},
    open: function() {{}}
  }};
  let lastReader = null;
  function FileReader() {{ lastReader = this; }}
  FileReader.prototype.readAsArrayBuffer = function(f) {{ this._file = f; }};
  function TextDecoder() {{}}
  TextDecoder.prototype.decode = function(u8) {{
    let s = "";
    for (let i = 0; i < u8.length; i++) s += String.fromCharCode(u8[i]);
    return s;
  }};

  const fn = new Function(
    "window", "document", "localStorage", "sessionStorage", "navigator", "fetch",
    "FileReader", "TextDecoder", "setTimeout", "clearTimeout",
    __MAIN_JS__
  );
  fn(
    window, document, localStore, sessionStore, navigator, fetch,
    FileReader, TextDecoder, function() {{ return 1; }}, function() {{}}
  );
  return {{ document: document, drainReq: drainReq, pendingReqs: pendingReqs, getLastReader: function() {{ return lastReader; }} }};
}}

function assert(cond, msg) {{ if (!cond) throw new Error("ASSERT_FAIL: " + msg); }}
function tick() {{ return new Promise(function(r) {{ Promise.resolve().then(function() {{ Promise.resolve().then(r); }}); }}); }}

(async function run() {{
  const browsersList = [
    {{ id: "arc", name: "Arc", engine: "chromium" }},
    {{ id: "helium", name: "Helium", engine: "chromium" }},
    {{ id: "zen", name: "Zen Browser", engine: "gecko" }},
    {{ id: "firefox", name: "Mozilla Firefox", engine: "gecko" }}
  ];

  // Browser A (Zen Browser) localStorage
  const zenBrowserLocalStorage = makeStorage();
  zenBrowserLocalStorage.setItem("bs_workbench_prefs_v1", '{{"ui_mode":"geek"}}');
  // Browser B (Helium Browser) separate localStorage
  const heliumBrowserLocalStorage = makeStorage();
  heliumBrowserLocalStorage.setItem("bs_workbench_prefs_v1", '{{"ui_mode":"geek"}}');

  // --- Load 1 in Browser A: empty localStorage -> auto-detects arc -> zen ---
  const page1 = bootPageWithStorage(zenBrowserLocalStorage);
  const scan1 = page1.drainReq("/api/scan");
  assert(scan1.body.source_browser === null && scan1.body.target_browser === null, "first boot sends null source/target");
  scan1.resolveJson({{
    viewer_browser_id: "zen",
    source_browsers: browsersList,
    target_browsers: browsersList,
    selected_source_id: "arc",
    selected_source_name: "Arc",
    selected_target_id: "zen",
    selected_target_name: "Zen Browser",
    selected_zen_path: "/zp/main",
    zen_running: true,
    zen_profiles: [{{ name: "Default", path: "/zp/main", schema_version: 16, running: true }}],
    rows: [{{ dir_name: "Default", display_name: "Default", spaces: [], total_rows: 3, encrypted_rows: 3, ls_origins_count: 1, ls_keys_count: 1, user_context_id: 0, container_name: "Default", match_reason: "d", needs_creation: false }}]
  }});
  await tick();
  page1.drainReq("/api/sites").resolveJson({{ sites: [] }});
  page1.drainReq("/api/extensions").resolveJson({{ extensions: [] }});
  await tick();
  await tick();

  let savedA = JSON.parse(zenBrowserLocalStorage.getItem("bs_last_browser_route_v1"));
  assert(savedA.source === "arc" && savedA.target === "zen", "initial resolved pair saved");

  // User changes source to "helium" and target to "firefox"
  const src1 = page1.document.getElementById("sourceBrowser");
  src1.value = "helium";
  src1.dispatchEvent({{ type: "change", target: src1 }});
  const tgt1 = page1.document.getElementById("targetBrowser");
  tgt1.value = "firefox";
  tgt1.dispatchEvent({{ type: "change", target: tgt1 }});

  savedA = JSON.parse(zenBrowserLocalStorage.getItem("bs_last_browser_route_v1"));
  assert(savedA.source === "helium" && savedA.target === "firefox", "eagerly saved helium -> firefox even before scan completes");
  assert(savedA.source_name === "Helium" && savedA.target_name === "Mozilla Firefox", "saved clean browser display names without (当前浏览器)");

  // Drain pending scans on page1 and click Swap ("firefox" -> "helium")
  page1.drainReq("/api/scan");
  const activeChangeScan = page1.drainReq("/api/scan");
  activeChangeScan.resolveJson({{
    viewer_browser_id: "zen",
    source_browsers: browsersList,
    target_browsers: browsersList,
    selected_source_id: "helium",
    selected_source_name: "Helium",
    selected_target_id: "firefox",
    selected_target_name: "Mozilla Firefox",
    selected_zen_path: "/ff/main",
    zen_running: false,
    zen_profiles: [{{ name: "default-release", path: "/ff/main", schema_version: 16, running: false }}],
    rows: []
  }});
  await tick();
  await tick();

  page1.document.getElementById("swapBrowsersBtn").click();
  savedA = JSON.parse(zenBrowserLocalStorage.getItem("bs_last_browser_route_v1"));
  assert(savedA.source === "firefox" && savedA.target === "helium", "swap immediately persisted firefox -> helium");

  // Simulate loading a .json bundle: must NOT pollute savedA.source with "__bundle__"
  page1.drainReq("/api/scan").resolveJson({{
    viewer_browser_id: "zen",
    source_browsers: browsersList,
    target_browsers: browsersList,
    selected_source_id: "firefox",
    selected_source_name: "Mozilla Firefox",
    selected_target_id: "helium",
    selected_target_name: "Helium",
    selected_zen_path: "/hel/Default",
    zen_running: false,
    zen_profiles: [{{ name: "Default", path: "/hel/Default", schema_version: 24, running: false }}],
    rows: []
  }});
  await tick();
  await tick();

  const bIn = page1.document.getElementById("bundleFileInput");
  bIn.dispatchEvent({{ type: "change", target: {{ files: [{{ name: "plain.json" }}], value: "plain.json" }} }});
  const jsonText = JSON.stringify({{ format: "browser-sessions-bundle", version: 1, profiles: [] }});
  const u8 = new Uint8Array(jsonText.length);
  for (let i = 0; i < jsonText.length; i++) u8[i] = jsonText.charCodeAt(i);
  page1.getLastReader().result = u8.buffer;
  const bProm = page1.getLastReader().onload();
  await tick();
  page1.drainReq("/api/scan").resolveJson({{
    viewer_browser_id: "zen",
    source_browsers: browsersList,
    target_browsers: browsersList,
    selected_source_id: "__bundle__",
    selected_source_name: "会话文件",
    selected_target_id: "helium",
    selected_target_name: "Helium",
    selected_zen_path: "/hel/Default",
    zen_running: false,
    zen_profiles: [{{ name: "Default", path: "/hel/Default", schema_version: 24, running: false }}],
    rows: []
  }});
  await tick();
  await bProm;
  savedA = JSON.parse(zenBrowserLocalStorage.getItem("bs_last_browser_route_v1"));
  assert(savedA.source === "firefox" && savedA.target === "helium", "bundle load preserved local source=firefox and target=helium");

  // --- Load 2 in Browser A (Page Refresh!): restores firefox -> helium immediately at 0ms and requests it in /api/scan ---
  const page2 = bootPageWithStorage(zenBrowserLocalStorage);
  assert(page2.document.getElementById("sourceBrowser").value === "firefox", "0ms refresh pre-filled sourceBrowser=firefox");
  assert(page2.document.getElementById("targetBrowser").value === "helium", "0ms refresh pre-filled targetBrowser=helium");
  assert(page2.document.getElementById("catalogLoadingText").textContent.indexOf("Mozilla Firefox → Helium") !== -1, "0ms refresh loading bar names remembered route");
  const scan2 = page2.drainReq("/api/scan");
  assert(scan2.body.source_browser === "firefox" && scan2.body.target_browser === "helium", "page refresh requested remembered source=firefox & target=helium");

  // --- Load 1 in Browser B (Helium): isolated localStorage is empty -> unaffected by Browser A ---
  const pageB = bootPageWithStorage(heliumBrowserLocalStorage);
  const scanB = pageB.drainReq("/api/scan");
  assert(scanB.body.source_browser === null && scanB.body.target_browser === null, "second browser has isolated localStorage");
  assert(heliumBrowserLocalStorage.getItem("bs_last_browser_route_v1") === null, "second browser localStorage untouched before scan resolves");

  print("JSC_V029_ROUTE_MEMORY_OK");
}})().catch(function(e) {{
  print("JSC_V029_ERROR: " + (e && e.stack ? e.stack : e));
  throw e;
}});
"""
        jsc_run = subprocess.run(
            [str(jsc_bin), "-e", harness_v029],
            capture_output=True,
            text=True,
            timeout=15,
        )
        self.assertEqual(jsc_run.returncode, 0, f"JSC v0.2.9 harness failed: {jsc_run.stdout}\\n{jsc_run.stderr}")
        self.assertIn("JSC_V029_ROUTE_MEMORY_OK", jsc_run.stdout)

    def test_18_v0210_blind_spots_shift_range_sso_psb_export_csrf_prefs_and_engine_guards(self) -> None:
        import base64
        import re

        # 1. Semver sorting & non-aliasing extension profile merge (EXT-05, EXT-06)
        self.assertGreater(
            mod._chromium_ext_version_sort_key("1.10.0_0"),
            mod._chromium_ext_version_sort_key("1.9.0_0"),
        )
        p_a = {
            "name": "Ext",
            "version": "1.9.0",
            "source_profiles": ["Default"],
            "sample_keys": ["k1"],
            "idb_databases": ["db1"],
            "storage_local_count": 2,
            "storage_sync_count": 1,
            "ext_ls_count": 3,
            "idb_item_count": 0,
            "has_config": True,
            "enabled": False,
        }
        p_b = {
            "name": "Ext",
            "version": "1.10.0",
            "source_profiles": ["Profile 1"],
            "sample_keys": ["k2"],
            "idb_databases": ["db2"],
            "storage_local_count": 1,
            "storage_sync_count": 0,
            "ext_ls_count": 5,
            "idb_item_count": 2,
            "has_config": True,
            "enabled": True,
        }
        merged_ext = mod._merge_ext_profile_item(dict(p_a), p_b)
        self.assertEqual(p_a["source_profiles"], ["Default"])
        self.assertEqual(merged_ext["source_profiles"], ["Default", "Profile 1"])
        self.assertEqual(merged_ext["ext_ls_count"], 5)
        self.assertEqual(merged_ext["version"], "1.10.0")
        self.assertTrue(merged_ext["enabled"])

        # 2. Discord conflict_policy="newer" rescues logged-out target & "skip" strips cross-engine keys (BS-3, BS-8)
        discord_ep = 1420070400000
        uid_b64 = base64.urlsafe_b64encode(b"123456789012345678").decode("ascii").rstrip("=")
        ts_sec = (int(time.time()) - 3600) - (discord_ep // 1000)
        ts_b64 = base64.urlsafe_b64encode(ts_sec.to_bytes(4, "big")).decode("ascii").rstrip("=")
        valid_tok = f"{uid_b64}.{ts_b64}.hmac_signature_stub_1234567890"

        zen_root = self.root / "zen_v0210_root"
        zen_prof = zen_root / "Profiles" / "p1.default"
        zen_prof.mkdir(parents=True, exist_ok=True)
        (zen_root / "profiles.ini").write_text(
            "[Profile0]\nName=Default\nIsRelative=1\nPath=Profiles/p1.default\nDefault=1\n",
            encoding="utf-8",
        )
        z_init_conn = sqlite3.connect(str(zen_prof / "cookies.sqlite"))
        mod._ensure_moz_cookies_initialized(z_init_conn)
        now_init_us = int(time.time() * 1_000_000)
        exp_init_ms = (int(time.time()) + 3600) * 1000
        # Thumbnail container (userContextId=4294967294) and privateBrowsingId=1 must NOT count as target-present!
        z_init_conn.execute(
            "INSERT INTO moz_cookies (originAttributes, name, value, host, path, expiry, lastAccessed, creationTime, isSecure, isHttpOnly, inBrowserElement, sameSite, schemeMap, isPartitionedAttributeSet, updateTime) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
            ("^userContextId=4294967294", "VISITOR", "thumb", ".youtube.com", "/", exp_init_ms, now_init_us, now_init_us, 1, 1, 0, 0, 2, 0, now_init_us),
        )
        z_init_conn.execute(
            "INSERT INTO moz_cookies (originAttributes, name, value, host, path, expiry, lastAccessed, creationTime, isSecure, isHttpOnly, inBrowserElement, sameSite, schemeMap, isPartitionedAttributeSet, updateTime) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
            ("^privateBrowsingId=1", "NID", "priv", ".google.com", "/", exp_init_ms, now_init_us, now_init_us, 1, 1, 0, 0, 2, 0, now_init_us),
        )
        z_init_conn.commit()
        z_init_conn.close()
        now_us = int(time.time() * 1_000_000)
        zp_info = mod.resolve_any_endpoint(str(zen_root), for_source=True).gecko_profiles[0]
        spec_d = mod.build_gecko_origin_spec("https://discord.com", 0)
        assert spec_d is not None
        # Target Zen has a VERY NEW (now_us + 60s) logged-out Discord LS state + cross-engine installation_id_v3
        mod.apply_local_storage_to_zen(
            zp_info,
            [([(spec_d, {"token": "null", "tokens": "{}", "installation_id_v3": '"old-gecko-install"'}, now_us + 60_000_000)], mod.ProfileImportStats("z", "z", 0, "Default"))],
            conflict_policy="overwrite",
            source_engine="gecko",
            now_us=now_us + 60_000_000,
        )
        # Source Chromium has an OLDER origin timestamp (now_us - 7200s) but a VALID logged-in token!
        st_newer = mod.ProfileImportStats("Default", "Default", 0, "Personal")
        mod.apply_local_storage_to_zen(
            zp_info,
            [([(spec_d, {"token": json.dumps(valid_tok), "installation_id_v3": '"chromium-install-should-strip"', "deviceProperties": '{"os":"Mac"}'}, now_us - 7200 * 1_000_000)], st_newer)],
            conflict_policy="newer",
            source_engine="chromium",
            now_us=now_us + 65_000_000,
        )
        zen_ls_after, _ = mod.read_gecko_profile_local_storage(zen_prof, use_cache=False)
        d_kv = zen_ls_after.get(0, {}).get("https://discord.com", {})
        self.assertEqual(d_kv.get("token"), json.dumps(valid_tok))
        self.assertNotIn("installation_id_v3", d_kv)
        self.assertNotIn("deviceProperties", d_kv)

        # 3. Gecko thumbnail/private container exclusion in _collect_target_domain_stats (BS-1)
        #    + DBSC __Secure-1PSIDTS detection & invalid cookie filtering in scan_any_site_catalog (BS-2)
        #    + SSO expansion AFTER only_auth_sites filter (EXT-09)

        cr_ud = self.root / "chrome_v0210" / "Google" / "Chrome" / "User Data"
        c_ts = self._chromium_ts(time.time() - 30)
        fut = self._chromium_ts(time.time() + 86400 * 10)
        self._create_arc_db(
            cr_ud / "Default" / "Network" / "Cookies",
            [
                # Google has auth cookie + DBSC short-lived __Secure-1PSIDTS
                (c_ts, ".google.com", "", "SID", "", encrypt_chromium_v10(self.passphrase, ".google.com", "sid_val"), "/", fut, 1, 1, c_ts, 1, 1, 2, c_ts),
                (c_ts, ".google.com", "", "__Secure-1PSIDTS", "", encrypt_chromium_v10(self.passphrase, ".google.com", "dbsc_rot"), "/", fut, 1, 1, c_ts, 1, 1, 2, c_ts),
                # YouTube only has a non-auth preference cookie (PREF), linked via Google SSO group!
                (c_ts, ".youtube.com", "", "PREF", "", encrypt_chromium_v10(self.passphrase, ".youtube.com", "f6=400"), "/", fut, 1, 0, c_ts, 1, 1, 2, c_ts),
                # Malformed control-char cookie name on bogus.example -> must be filtered out of catalog!
                (c_ts, ".bogus.example", "", "bad\x01name", "", encrypt_chromium_v10(self.passphrase, ".bogus.example", "v"), "/", fut, 1, 0, c_ts, 1, 1, 2, c_ts),
            ],
        )
        src_ep = mod.resolve_any_endpoint(str(cr_ud), for_source=True)
        tgt_ep = mod.resolve_any_endpoint(str(zen_root))
        cat_items = mod.scan_any_site_catalog(src_ep, target_ep=tgt_ep)
        by_dom = {item.base_domain: item for item in cat_items}
        self.assertNotIn("bogus.example", by_dom)
        self.assertIn("google.com", by_dom)
        self.assertTrue(by_dom["google.com"].is_dbsc_risk)
        self.assertEqual(by_dom["google.com"].zen_existing_count, 0)
        self.assertEqual(by_dom["youtube.com"].zen_existing_count, 0)

        # Migrate with only_auth_sites=True and auto_link_sso=True: youtube.com MUST be pulled in via Google SSO!
        rep_sso = mod.run_universal_session_migration(
            source_selector=str(cr_ud),
            target_selector=str(zen_root),
            only_auth_sites=True,
            auto_link_sso=True,
            explicit_passphrase=self.passphrase,
        )
        self.assertGreaterEqual(rep_sso.summary_totals()["added"], 3)
        conn_z = sqlite3.connect(str(zen_prof / "cookies.sqlite"))
        yt_rows = conn_z.execute("SELECT name FROM moz_cookies WHERE host='.youtube.com' AND originAttributes=''").fetchall()
        conn_z.close()
        self.assertEqual([r[0] for r in yt_rows], ["PREF"])

        # Create a fake storage-sync-v2.sqlite-wal sidecar and verify rollback_zen_backup cleans it up (BS-5)
        (zen_prof / "storage-sync-v2.sqlite-wal").write_bytes(b"stale-wal")
        mod.rollback_zen_backup(zp_info)
        self.assertFalse((zen_prof / "storage-sync-v2.sqlite-wal").exists())

        # 4. HTTP Server guards: 403 csrf_expired, 413 payload_too_large, stale zen_profile fallback,
        #    encrypted .psb /api/export round-trip, and UTF-8 /extensions-guide 404 page
        srv, csrf_tok = mod.create_gui_http_server(arc_path=str(cr_ud), zen_path=str(zen_root), port=0)
        th = threading.Thread(target=srv.serve_forever, daemon=True)
        th.start()
        try:
            base_u = f"http://127.0.0.1:{srv.server_address[1]}"
            # 403 csrf_expired
            bad_req = urllib.request.Request(
                base_u + "/api/scan",
                data=b"{}",
                headers={"Content-Type": "application/json", "X-Arc2Zen-Token": "wrong-token"},
                method="POST",
            )
            with self.assertRaises(urllib.error.HTTPError) as cm403:
                urllib.request.urlopen(bad_req, timeout=5)
            self.assertEqual(cm403.exception.code, 403)
            err403 = json.loads(cm403.exception.read().decode("utf-8"))
            self.assertEqual(err403.get("code"), "csrf_expired")

            # Stale zen_profile fallback in /api/scan (S3-04)
            stale_prof_req = urllib.request.Request(
                base_u + "/api/scan",
                data=json.dumps({"zen_profile": "/nonexistent/deleted/gecko.profile"}).encode("utf-8"),
                headers={"Content-Type": "application/json", "X-Arc2Zen-Token": csrf_tok},
                method="POST",
            )
            with urllib.request.urlopen(stale_prof_req, timeout=5) as r_sp:
                sp_data = json.loads(r_sp.read().decode("utf-8"))
            self.assertEqual(Path(sp_data["selected_zen_path"]).resolve(), zen_prof.resolve())

            # Encrypted .psb /api/export + /api/decode_bundle round-trip (S3-03)
            bundle_sample = {
                "format": "browser-sessions-bundle",
                "version": 2,
                "source": {"browser_id": "chrome"},
                "profiles": [{"id": "Default", "label": "Default", "cookies": [], "local_storage": {}}],
            }
            exp_psb_req = urllib.request.Request(
                base_u + "/api/export",
                data=json.dumps({"bundle_data": bundle_sample, "passphrase": "unit-test-psb-secret"}).encode("utf-8"),
                headers={"Content-Type": "application/json", "X-Arc2Zen-Token": csrf_tok},
                method="POST",
            )
            with urllib.request.urlopen(exp_psb_req, timeout=5) as r_psb:
                psb_res = json.loads(r_psb.read().decode("utf-8"))
            self.assertTrue(psb_res.get("encrypted"))
            self.assertTrue(psb_res["filename"].endswith(".psb"))
            raw_psb = base64.b64decode(psb_res["psb_b64"])
            self.assertTrue(raw_psb.startswith(b"PSBE1\x00"))
            dec_bundle = mod.deserialize_session_bundle_bytes(raw_psb, passphrase="unit-test-psb-secret")
            self.assertEqual(dec_bundle["format"], "browser-sessions-bundle")

            # Clean UTF-8 404 on /extensions-guide when none generated (S3-08)
            with self.assertRaises(urllib.error.HTTPError) as cm404:
                urllib.request.urlopen(base_u + "/extensions-guide", timeout=5)
            self.assertEqual(cm404.exception.code, 404)
            body404 = cm404.exception.read().decode("utf-8")
            self.assertIn("当前暂无待处理的拓展安装向导", body404)
        finally:
            srv.shutdown()
            srv.server_close()

        # 5. Frontend JavaScriptCore verification:
        #    - Shift-click multi-row range selection on sites & extensions (S3-01)
        #    - SSO preset propagation & "+1 SSO关联" summary count (S3-02)
        #    - Shift+Click encrypted .psb export (S3-03)
        #    - 403 csrf_expired transparent token refresh & retry (S3-05)
        #    - bs_workbench_prefs_v1 persistence across reloads (S3-04)
        jsc_bin = Path("/System/Library/Frameworks/JavaScriptCore.framework/Versions/Current/Helpers/jsc")
        if not jsc_bin.is_file():
            return

        rendered = mod.GUI_TEMPLATE.replace("__CSRF_TOKEN__", json.dumps("old-csrf-1")).replace("__TOOL_VERSION__", mod.TOOL_VERSION)
        scripts = re.findall(r"<script\b[^>]*>(.*?)</script>", rendered, flags=re.S | re.I)
        main_js = scripts[-1]
        id_tags = re.findall(r"<([a-zA-Z0-9]+)\b[^>]*\bid=\"([^\"]+)\"[^>]*>", rendered)

        harness_v0210 = f"""
const __ID_TAGS__ = {json.dumps(id_tags)};
const __MAIN_JS__ = {json.dumps(main_js)};

function makeStorage() {{
  const map = Object.create(null);
  return {{
    getItem: function(k) {{ return Object.prototype.hasOwnProperty.call(map, k) ? map[k] : null; }},
    setItem: function(k, v) {{ map[String(k)] = String(v); }},
    removeItem: function(k) {{ delete map[String(k)]; }}
  }};
}}

function bootV0210Page(localStore, opts) {{
  const options = opts || {{}};
  function makeClassList() {{
    const set = new Set();
    return {{
      add: function() {{ for (let i = 0; i < arguments.length; i++) set.add(String(arguments[i])); }},
      remove: function() {{ for (let i = 0; i < arguments.length; i++) set.delete(String(arguments[i])); }},
      toggle: function(cls, force) {{
        const next = (force === undefined) ? !set.has(cls) : Boolean(force);
        if (next) set.add(cls); else set.delete(cls);
        return next;
      }},
      contains: function(cls) {{ return set.has(cls); }},
      _resetFrom: function(s) {{
        set.clear();
        String(s || "").split(/\\s+/).filter(Boolean).forEach(function(c) {{ set.add(c); }});
      }}
    }};
  }}

  const byId = Object.create(null);
  const presetBtns = [];
  let lastDownload = null;
  function makeEl(tag, id) {{
    const listeners = Object.create(null);
    const attrs = Object.create(null);
    const cl = makeClassList();
    const el = {{
      tagName: String(tag || "DIV").toUpperCase(),
      id: id || "",
      hidden: false,
      disabled: false,
      checked: true,
      textContent: "",
      title: "",
      href: "",
      download: "",
      dataset: Object.create(null),
      style: Object.create(null),
      children: [],
      classList: cl,
      _innerHTML: "",
      _value: "",
      set className(v) {{ cl._resetFrom(v); }},
      get className() {{ return ""; }},
      set innerHTML(v) {{
        this._innerHTML = String(v == null ? "" : v);
        this.children = [];
        if (this.tagName === "SELECT" && this._innerHTML.indexOf("<option") !== -1) {{
          const optRe = /<option([^>]*)>(.*?)<\\/option>/gi;
          let m;
          while ((m = optRe.exec(this._innerHTML)) !== null) {{
            const o = makeEl("OPTION", "");
            const vm = /value="([^"]*)"/.exec(m[1]);
            o._value = vm ? vm[1] : "";
            o.disabled = /\\bdisabled\\b/.test(m[1]);
            o.selected = /\\bselected\\b/.test(m[1]);
            o.textContent = m[2];
            this.children.push(o);
          }}
        }}
        const cbMatch = /class="profCheck"\\s+value="([^"]*)"/.exec(this._innerHTML);
        if (cbMatch) {{
          const cb = makeEl("INPUT", "");
          cb.classList.add("profCheck");
          cb._value = cbMatch[1];
          cb.checked = /\\bchecked\\b/.test(this._innerHTML);
          this._profCb = cb;
          this.children.push(cb);
        }} else {{
          this._profCb = null;
        }}
      }},
      get innerHTML() {{ return this._innerHTML; }},
      appendChild: function(ch) {{ this.children.push(ch); return ch; }},
      remove: function() {{}},
      click: function() {{
        if (this.tagName === "A" && this.download) {{
          lastDownload = {{ download: this.download, href: this.href }};
        }}
        this.dispatchEvent({{ type: "click", target: this }});
      }},
      focus: function() {{}},
      blur: function() {{}},
      scrollIntoView: function() {{}},
      setAttribute: function(k, v) {{ attrs[k] = String(v); }},
      getAttribute: function(k) {{ return Object.prototype.hasOwnProperty.call(attrs, k) ? attrs[k] : null; }},
      addEventListener: function(type, fn) {{
        if (!listeners[type]) listeners[type] = [];
        listeners[type].push(fn);
      }},
      dispatchEvent: function(ev) {{
        const e = ev || {{}};
        if (!e.target) e.target = this;
        if (!e.stopPropagation) e.stopPropagation = function() {{}};
        if (!e.preventDefault) e.preventDefault = function() {{}};
        const arr = listeners[e.type] || [];
        for (let i = 0; i < arr.length; i++) arr[i].call(this, e);
      }},
      querySelector: function(sel) {{
        if (sel === "input" && this._profCb) return this._profCb;
        return null;
      }},
      closest: function() {{ return null; }},
      get options() {{
        if (this.tagName !== "SELECT") return undefined;
        const out = [];
        function walk(node) {{
          for (let i = 0; i < node.children.length; i++) {{
            const c = node.children[i];
            if (c.tagName === "OPTION") out.push(c);
            else if (c.children && c.children.length) walk(c);
          }}
        }}
        walk(this);
        return out;
      }},
      get selectedIndex() {{
        if (this.tagName !== "SELECT") return -1;
        const opts = this.options;
        for (let i = 0; i < opts.length; i++) if (opts[i].selected) return i;
        return opts.length ? 0 : -1;
      }},
      get value() {{
        if (this.tagName !== "SELECT") return this._value;
        const opts = this.options;
        const idx = this.selectedIndex;
        return (idx >= 0 && opts[idx]) ? opts[idx].value : this._value;
      }},
      set value(v) {{
        const sv = String(v == null ? "" : v);
        this._value = sv;
        if (this.tagName === "SELECT") {{
          const opts = this.options;
          for (let i = 0; i < opts.length; i++) opts[i].selected = (opts[i].value === sv);
        }}
      }}
    }};
    if (id) byId[id] = el;
    return el;
  }}

  __ID_TAGS__.forEach(function(pair) {{
    const el = makeEl(pair[0], pair[1]);
    if (pair[1] === "sourceBrowser" || pair[1] === "targetBrowser" || pair[1] === "zenProfile") {{
      el.innerHTML = '<option value="">正在检测…</option>';
    }}
    if (pair[1] === "conflictPolicy") {{
      el.innerHTML = '<option value="overwrite" selected>overwrite</option><option value="newer">newer</option><option value="skip">skip</option>';
    }}
    if (pair[1] === "siteSort" || pair[1] === "extSort") el._value = "alpha";
    if (pair[1] === "siteSearch" || pair[1] === "extSearch") el._value = "";
    if (["noticeBar", "clearBundleBtn", "mappingDrawer", "extFilterTabs", "installMissingExtWrap", "catalogLoadingBar", "extsInspectorWrap", "reportPanel", "openExtGuideBtn", "openTargetBtn", "spinDry", "spinImp", "spinExp", "spinRb", "spinOpenTgt", "spinBundle", "zenStatusSpinner"].indexOf(pair[1]) !== -1) {{
      el.hidden = true;
    }}
  }});

  ["auth", "ls", "missing", "none"].forEach(function(mode) {{
    const b = makeEl("BUTTON", "");
    b.dataset.preset = mode;
    presetBtns.push(b);
  }});

  const docEl = makeEl("HTML", "");
  const docBody = makeEl("BODY", "");
  const document = {{
    documentElement: docEl,
    body: docBody,
    activeElement: docBody,
    createElement: function(tag) {{ return makeEl(tag, ""); }},
    getElementById: function(id) {{ return byId[id]; }},
    querySelectorAll: function(sel) {{
      if (sel === "[data-preset]") return presetBtns;
      if (sel === ".profCheck" || sel === ".profCheck:checked") {{
        const strip = byId["profilesStrip"];
        const cbs = [];
        if (strip) {{
          strip.children.forEach(function(lbl) {{
            if (lbl._profCb && (sel === ".profCheck" || lbl._profCb.checked)) cbs.push(lbl._profCb);
          }});
        }}
        return cbs;
      }}
      return [];
    }},
    addEventListener: function() {{}}
  }};

  let serverCsrf = options.serverCsrf || "old-csrf-1";
  const calls = [];
  let lastBlobParts = null;
  function BlobMock(parts, bopts) {{
    this.parts = parts;
    this.type = (bopts && bopts.type) || "";
    lastBlobParts = parts;
  }}

  function fetch(path, init) {{
    const method = (init && init.method) || "GET";
    if (method === "GET" && path === "/") {{
      return Promise.resolve({{
        ok: true,
        status: 200,
        text: function() {{ return Promise.resolve('<script>let TOKEN = "' + serverCsrf + '";</script>'); }}
      }});
    }}
    const hdrTok = init && init.headers && (init.headers["X-Arc2Zen-Token"] || init.headers["X-C2F-Token"]);
    const body = init && init.body ? JSON.parse(init.body) : {{}};
    calls.push({{ path: path, token: hdrTok, body: body }});
    if (hdrTok !== serverCsrf) {{
      return Promise.resolve({{
        ok: false,
        status: 403,
        text: function() {{ return Promise.resolve(JSON.stringify({{ error: "Invalid CSRF token", code: "csrf_expired" }})); }}
      }});
    }}
    if (path === "/api/scan") {{
      return Promise.resolve({{
        ok: true,
        status: 200,
        text: function() {{
          return Promise.resolve(JSON.stringify({{
            viewer_browser_id: "zen",
            source_browsers: [{{ id: "helium", name: "Helium", engine: "chromium" }}, {{ id: "zen", name: "Zen Browser", engine: "gecko" }}],
            target_browsers: [{{ id: "helium", name: "Helium", engine: "chromium" }}, {{ id: "zen", name: "Zen Browser", engine: "gecko" }}],
            selected_source_id: "helium",
            selected_source_name: "Helium",
            selected_target_id: "zen",
            selected_target_name: "Zen Browser",
            selected_zen_path: body.zen_profile || "/zen/p1",
            zen_running: false,
            zen_profiles: [
              {{ name: "Default", path: "/zen/p1", schema_version: 16, running: false }},
              {{ name: "Work", path: "/zen/p2", schema_version: 16, running: false }}
            ],
            rows: [
              {{ dir_name: "Default", display_name: "Main", spaces: [], total_rows: 5, encrypted_rows: 5, ls_origins_count: 1, ls_keys_count: 2, user_context_id: 0, container_name: "Default", match_reason: "m", needs_creation: false }},
              {{ dir_name: "Profile 1", display_name: "Side", spaces: [], total_rows: 3, encrypted_rows: 3, ls_origins_count: 0, ls_keys_count: 0, user_context_id: 0, container_name: "Default", match_reason: "m", needs_creation: false }}
            ]
          }}));
        }}
      }});
    }}
    if (path === "/api/sites") {{
      return Promise.resolve({{
        ok: true,
        status: 200,
        text: function() {{
          return Promise.resolve(JSON.stringify({{
            sites: [
              {{ base_domain: "a.example", has_auth_signal: true, is_tracker_domain: false, non_waf_unpart_persistent_count: 2, ls_key_count: 0, zen_existing_count: 0, zen_ls_key_count: 0, sso_linked_domains: [] }},
              {{ base_domain: "b.example", has_auth_signal: false, is_tracker_domain: false, non_waf_unpart_persistent_count: 2, ls_key_count: 0, zen_existing_count: 0, zen_ls_key_count: 0, sso_linked_domains: [] }},
              {{ base_domain: "c.example", has_auth_signal: false, is_tracker_domain: false, non_waf_unpart_persistent_count: 2, ls_key_count: 0, zen_existing_count: 0, zen_ls_key_count: 0, sso_linked_domains: [] }},
              {{ base_domain: "google.com", has_auth_signal: true, is_tracker_domain: false, non_waf_unpart_persistent_count: 4, ls_key_count: 1, zen_existing_count: 0, zen_ls_key_count: 0, sso_linked_domains: ["youtube.com"] }},
              {{ base_domain: "youtube.com", has_auth_signal: false, is_tracker_domain: false, non_waf_unpart_persistent_count: 1, ls_key_count: 0, zen_existing_count: 0, zen_ls_key_count: 0, sso_linked_domains: ["google.com"] }}
            ]
          }}));
        }}
      }});
    }}
    if (path === "/api/extensions") {{
      return Promise.resolve({{
        ok: true,
        status: 200,
        text: function() {{
          return Promise.resolve(JSON.stringify({{
            extensions: [
              {{ ext_key: "e1", name: "Alpha", can_migrate: true, enabled: false, has_config: true, target_installed: false }},
              {{ ext_key: "e2", name: "Beta", can_migrate: true, enabled: false, has_config: true, target_installed: false }},
              {{ ext_key: "e3", name: "Gamma", can_migrate: true, enabled: false, has_config: true, target_installed: false }}
            ]
          }}));
        }}
      }});
    }}
    if (path === "/api/export") {{
      if (body.passphrase) {{
        return Promise.resolve({{
          ok: true,
          status: 200,
          text: function() {{
            return Promise.resolve(JSON.stringify({{
              encrypted: true,
              psb_b64: "UFNCRTEAAQID",
              filename: "sessions-helium-test.psb"
            }}));
          }}
        }});
      }}
      return Promise.resolve({{
        ok: true,
        status: 200,
        text: function() {{
          return Promise.resolve(JSON.stringify({{
            bundle: {{ format: "browser-sessions-bundle", profiles: [] }},
            filename: "sessions-helium-test.json"
          }}));
        }}
      }});
    }}
    return Promise.resolve({{ ok: true, status: 200, text: function() {{ return Promise.resolve("{{}}"); }} }});
  }}

  const win = {{
    __ARC2ZEN_PREVIEW_DATA__: null,
    innerWidth: 1440,
    innerHeight: 900,
    location: {{ search: "", pathname: "/", hash: "" }},
    history: {{ replaceState: function() {{}} }},
    confirm: function() {{ return true; }},
    prompt: function() {{ return "shift-psb-pass"; }},
    open: function() {{}}
  }};

  const fn = new Function(
    "window", "document", "localStorage", "sessionStorage", "navigator",
    "fetch", "setTimeout", "clearTimeout", "URL", "Blob", "FileReader", "TextDecoder",
    __MAIN_JS__ + "\\nreturn {{ clickSiteRow: function(idx, shift) {{ applyRangeSelection(idx, !selectedDomains.has(visibleList[idx].base_domain), shift); }}, clickExtRow: function(idx, shift) {{ applyExtRangeSelection(idx, !selectedExtIds.has(visibleExtList[idx].ext_key), shift); }}, getSelectedSites: function() {{ return Array.from(selectedDomains).sort(); }}, getSelectedExts: function() {{ return Array.from(selectedExtIds).sort(); }}, setView: setViewMode }};"
  );
  const hooks = fn(
    win, document, localStore, makeStorage(), {{ userAgentData: {{ brands: [] }} }},
    fetch, function() {{ return 1; }}, function() {{}},
    {{ createObjectURL: function() {{ return "blob:test"; }}, revokeObjectURL: function() {{}} }},
    BlobMock, function() {{}}, function() {{ this.decode = function() {{ return "{{}}"; }}; }}
  );
  return {{
    document: document,
    hooks: hooks,
    presetBtns: presetBtns,
    calls: calls,
    rotateServerCsrf: function(nextTok) {{ serverCsrf = nextTok; }},
    getLastDownload: function() {{ return lastDownload; }},
    getLastBlobParts: function() {{ return lastBlobParts; }}
  }};
}}

function assert(cond, msg) {{
  if (!cond) throw new Error("Assertion failed: " + msg);
}}
function tick() {{ return new Promise(function(r) {{ r(); }}); }}

(async function() {{
  const store = makeStorage();
  store.setItem("bs_workbench_prefs_v1", '{{"ui_mode":"geek"}}');
  // Start with a rotated server CSRF token so initial /api/scan hits 403 csrf_expired and auto-heals!
  const p1 = bootV0210Page(store, {{ serverCsrf: "hot-restarted-csrf-2" }});
  for (let i = 0; i < 25; i++) await tick();

  assert(p1.calls.length >= 4, "403 csrf_expired triggered retry + catalog loads (got " + p1.calls.length + ")");
  assert(p1.calls[0].token === "old-csrf-1" && p1.calls[1].token === "hot-restarted-csrf-2", "TOKEN refreshed transparently after 403");

  // 1. Clear all sites ("none" preset), then Shift-select index 0 -> index 2 (a.example, b.example, c.example)
  const noneBtn = p1.presetBtns.filter(function(b) {{ return b.dataset.preset === "none"; }})[0];
  noneBtn.click();
  assert(p1.hooks.getSelectedSites().length === 0, "cleared sites");
  p1.hooks.clickSiteRow(0, false);
  p1.hooks.clickSiteRow(2, true);
  assert(JSON.stringify(p1.hooks.getSelectedSites()) === JSON.stringify(["a.example", "b.example", "c.example"]), "Shift-click selected inclusive site range 0..2");

  // 2. Extension Shift-click range 0..2
  p1.hooks.clickExtRow(0, false);
  p1.hooks.clickExtRow(2, true);
  assert(JSON.stringify(p1.hooks.getSelectedExts()) === JSON.stringify(["e1", "e2", "e3"]), "Shift-click selected inclusive ext range 0..2");

  // 3. "auth" preset propagates google.com -> youtube.com via SSO; unchecking youtube.com shows "+1 SSO关联"
  const authBtn = p1.presetBtns.filter(function(b) {{ return b.dataset.preset === "auth"; }})[0];
  authBtn.click();
  assert(p1.hooks.getSelectedSites().indexOf("youtube.com") !== -1, "auth preset auto-linked youtube.com via google.com SSO");
  // Uncheck youtube.com (index 4 in alpha-sorted list) while autoLinkSso remains checked:
  // wait - unchecking youtube.com with autoLinkSso also unchecks google.com if bidirectional; so temporarily uncheck autoLinkSso, uncheck youtube.com, re-check autoLinkSso:
  p1.document.getElementById("autoLinkSso").checked = false;
  p1.hooks.clickSiteRow(4, false);
  p1.document.getElementById("autoLinkSso").checked = true;
  p1.document.getElementById("autoLinkSso").dispatchEvent({{ type: "change" }});
  assert(p1.document.getElementById("selectionSummary").textContent.indexOf("+1 SSO关联") !== -1, "summary bar displays +1 SSO关联");

  // 4. Shift+Click on #btnExport exports encrypted .psb binary blob
  p1.document.getElementById("btnExport").dispatchEvent({{ type: "click", shiftKey: true }});
  for (let i = 0; i < 6; i++) await tick();
  const dl = p1.getLastDownload();
  assert(dl && dl.download === "sessions-helium-test.psb", "Shift+Click downloaded .psb file");
  const blobU8 = p1.getLastBlobParts()[0];
  assert(blobU8[0] === 0x50 && blobU8[1] === 0x53 && blobU8[2] === 0x42 && blobU8[3] === 0x45, "decoded binary PSBE header");

  // 5. Persist workbench preferences (conflictPolicy=newer, stripWafCookies=false, zenProfile=/zen/p2, view=extensions, unchecked Profile 1)
  const cp = p1.document.getElementById("conflictPolicy");
  cp.value = "newer";
  cp.dispatchEvent({{ type: "change" }});
  const sw = p1.document.getElementById("stripWafCookies");
  sw.checked = false;
  sw.dispatchEvent({{ type: "change" }});
  const zp = p1.document.getElementById("zenProfile");
  zp.value = "/zen/p2";
  zp.dispatchEvent({{ type: "change", target: zp }});
  for (let i = 0; i < 6; i++) await tick();
  const profBoxes = p1.document.querySelectorAll(".profCheck");
  profBoxes[1].checked = false;
  profBoxes[1].dispatchEvent({{ type: "change" }});
  for (let i = 0; i < 6; i++) await tick();
  p1.hooks.setView("extensions");

  // Reload page with same localStorage -> verifies full preference restoration!
  const p2 = bootV0210Page(store, {{ serverCsrf: "hot-restarted-csrf-2" }});
  assert(p2.document.getElementById("conflictPolicy").value === "newer", "restored conflictPolicy=newer");
  assert(p2.document.getElementById("stripWafCookies").checked === false, "restored stripWafCookies=false");
  assert(p2.document.getElementById("extsInspectorWrap").hidden === false, "restored extensions active view");
  for (let i = 0; i < 20; i++) await tick();
  assert(p2.document.getElementById("zenProfile").value === "/zen/p2", "restored remembered target profile /zen/p2");
  const p2Boxes = p2.document.querySelectorAll(".profCheck");
  assert(p2Boxes[0].checked === true && p2Boxes[1].checked === false, "restored unchecked source profile selection");

  print("JSC_V0210_BLIND_SPOTS_OK");
}})().catch(function(e) {{
  print("JSC_V0210_ERROR: " + (e && e.message ? e.message : e) + "\\n" + (e && e.stack ? e.stack : ""));
  throw e;
}});
"""
        jsc_run = subprocess.run(
            [str(jsc_bin), "-e", harness_v0210],
            capture_output=True,
            text=True,
            timeout=15,
        )
        self.assertEqual(jsc_run.returncode, 0, f"JSC v0.2.10 harness failed: {jsc_run.stdout}\\n{jsc_run.stderr}")
        self.assertIn("JSC_V0210_BLIND_SPOTS_OK", jsc_run.stdout)

    def test_19_v0211_multi_container_roundtrip_partition_ports_sessionstore_idb_newer_and_gui_guards(self) -> None:
        import os
        import re

        now_us = int(time.time() * 1_000_000)

        # 1. CHIPS partitionKey custom port & IPv6 lossless round-trip (BS11-08)
        pk_port = mod.format_gecko_partition_key("https://sub.example.com:8443")
        self.assertEqual(
            mod._decode_gecko_partition_key_to_top_site(f"^partitionKey={pk_port}", include_port=True),
            "https://example.com:8443",
        )
        self.assertEqual(
            mod._decode_gecko_partition_key_to_top_site(f"^partitionKey={pk_port}", include_port=False),
            "https://example.com",
        )
        pk_v6 = mod.format_gecko_partition_key("https://[2001:db8::1]:9443")
        self.assertEqual(
            mod._decode_gecko_partition_key_to_top_site(f"^partitionKey={pk_v6}", include_port=True),
            "https://[2001:db8::1]:9443",
        )

        # 2. _parse_gecko_storage_origin_dir_name rejects privateBrowsingId & userContextId >= 0x7FFFFFFF (BS11-04)
        self.assertIsNone(mod._parse_gecko_storage_origin_dir_name("https+++github.com^privateBrowsingId=1"))
        self.assertIsNone(mod._parse_gecko_storage_origin_dir_name("https+++github.com^userContextId=4294967295"))
        self.assertIsNone(mod._parse_gecko_storage_origin_dir_name("https+++github.com^firstPartyDomain=github.com"))
        self.assertEqual(
            mod._parse_gecko_storage_origin_dir_name("https+++github.com^userContextId=2"),
            ("https://github.com", 2),
        )

        # 3. sanitize_gecko_sessionstore_for_domains preserves active tab URL when target domain is only in back-history (BS11-02)
        ss_prof = self.root / "zen_ss_v0211"
        ss_prof.mkdir(parents=True, exist_ok=True)
        raw_ss = {
            "windows": [
                {
                    "tabs": [
                        {
                            "entries": [
                                {"url": "https://discord.com/channels/@me", "title": "Discord"},
                                {"url": "https://github.com/0-V-linuxdo/browser-sessions", "title": "Repo"},
                            ],
                            "index": 2,
                            "scroll": {"scroll": "0,240"},
                            "_zenPinnedInitialState": {
                                "entries": [
                                    {"url": "https://discord.com/login", "title": "Login"},
                                    {"url": "https://github.com/", "title": "GitHub"},
                                ],
                                "index": 2,
                            },
                        }
                    ]
                }
            ]
        }
        (ss_prof / "zen-sessions.jsonlz4").write_bytes(compress_mozlz4_literals(json.dumps(raw_ss).encode("utf-8")))
        mod.sanitize_gecko_sessionstore_for_domains(ss_prof, target_base_domains={"discord.com"}, dry_run=False)
        after_ss = json.loads(mod.decompress_mozlz4((ss_prof / "zen-sessions.jsonlz4").read_bytes()).decode("utf-8"))
        t0 = after_ss["windows"][0]["tabs"][0]
        self.assertEqual(len(t0["entries"]), 1)
        self.assertEqual(t0["entries"][0]["url"], "https://github.com/0-V-linuxdo/browser-sessions")
        self.assertEqual(t0["index"], 1)
        self.assertIn("scroll", t0)
        self.assertEqual(t0["_zenPinnedInitialState"]["entries"][0]["url"], "https://github.com/")

        # 4. Multi-container Gecko -> Bundle -> Gecko isolation + Gecko -> Chromium cid=0 priority
        #    + Firebase IDB conflict_policy="newer" right after LS write + private cookie cohort protection (BS11-05, 07, 09, 10, 14)
        ff_src = self.root / "ff_multi_v0211"
        ff_prof = ff_src / "Profiles" / "p1.default"
        ff_prof.mkdir(parents=True, exist_ok=True)
        (ff_src / "profiles.ini").write_text(
            "[Profile0]\nName=default-release\nIsRelative=1\nPath=Profiles/p1.default\nDefault=1\n",
            encoding="utf-8",
        )
        (ff_prof / "containers.json").write_text(
            json.dumps({
                "version": 5,
                "lastUserContextId": 2,
                "identities": [
                    {"userContextId": 2, "public": True, "icon": "briefcase", "color": "orange", "name": "Work"},
                    {"userContextId": 4294967295, "public": False, "name": "userContextIdInternal.webextStorageLocal"},
                ],
            }),
            encoding="utf-8",
        )
        fconn = sqlite3.connect(str(ff_prof / "cookies.sqlite"))
        mod._ensure_moz_cookies_initialized(fconn)
        exp_ms = (int(time.time()) + 7200) * 1000
        # Valid cid=0, valid cid=2, plus privateBrowsingId=1 and expired row (for /api/scan count check BS11-17)
        fconn.execute(
            "INSERT INTO moz_cookies (originAttributes, name, value, host, path, expiry, lastAccessed, creationTime, isSecure, isHttpOnly, inBrowserElement, sameSite, schemeMap, isPartitionedAttributeSet, updateTime) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
            ("", "gh_sess", "personal_ck", ".github.com", "/", exp_ms, now_us, now_us, 1, 1, 0, 0, 2, 0, now_us),
        )
        fconn.execute(
            "INSERT INTO moz_cookies (originAttributes, name, value, host, path, expiry, lastAccessed, creationTime, isSecure, isHttpOnly, inBrowserElement, sameSite, schemeMap, isPartitionedAttributeSet, updateTime) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
            ("^userContextId=2", "gh_sess", "work_ck", ".github.com", "/", exp_ms, now_us + 1, now_us + 1, 1, 1, 0, 0, 2, 0, now_us + 1),
        )
        fconn.execute(
            "INSERT INTO moz_cookies (originAttributes, name, value, host, path, expiry, lastAccessed, creationTime, isSecure, isHttpOnly, inBrowserElement, sameSite, schemeMap, isPartitionedAttributeSet, updateTime) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
            ("^privateBrowsingId=1", "gh_priv", "secret_priv", ".github.com", "/", exp_ms, now_us + 2, now_us + 2, 1, 1, 0, 0, 2, 0, now_us + 2),
        )
        fconn.commit()
        fconn.close()

        ff_zp = mod.resolve_any_endpoint(str(ff_src), for_source=True).gecko_profiles[0]
        spec_c0 = mod.build_gecko_origin_spec("https://github.com", 0)
        spec_c2 = mod.build_gecko_origin_spec("https://github.com", 2)
        assert spec_c0 and spec_c2
        mod.apply_local_storage_to_zen(
            ff_zp,
            [
                ([(spec_c0, {"acct": "personal_ls"}, now_us - 30_000_000)], mod.ProfileImportStats("d", "d", 0, "Default")),
                ([(spec_c2, {"acct": "work_ls"}, now_us)], mod.ProfileImportStats("w", "w", 2, "Work")),
            ],
            conflict_policy="overwrite",
            source_engine="gecko",
            now_us=now_us,
        )
        # Also create a private-browsing LS dir that must be ignored!
        priv_ls_dir = ff_prof / "storage" / "default" / "https+++github.com^privateBrowsingId=1" / "ls"
        priv_ls_dir.mkdir(parents=True, exist_ok=True)

        # Export multi-container Gecko to bundle: flat local_storage must keep cid=0 ("personal_ls"), while local_storage_by_container keeps both "0" and "2"!
        b_multi = mod.export_sessions_to_bundle_dict(source_selector=str(ff_src))
        self.assertEqual(b_multi["profiles"][0]["local_storage"]["https://github.com"]["acct"], "personal_ls")
        self.assertEqual(b_multi["profiles"][0]["local_storage_by_container"]["0"]["https://github.com"]["acct"], "personal_ls")
        self.assertEqual(b_multi["profiles"][0]["local_storage_by_container"]["2"]["https://github.com"]["acct"], "work_ls")

        # Import bundle into fresh Zen target (with an existing privateBrowsingId=1 cookie that must NOT be purged!)
        zen_tgt = self.root / "zen_multi_tgt_v0211"
        zen_tgt_p = zen_tgt / "Profiles" / "z1.default"
        zen_tgt_p.mkdir(parents=True, exist_ok=True)
        (zen_tgt / "profiles.ini").write_text(
            "[Profile0]\nName=Default\nIsRelative=1\nPath=Profiles/z1.default\nDefault=1\n",
            encoding="utf-8",
        )
        zt_conn = sqlite3.connect(str(zen_tgt_p / "cookies.sqlite"))
        mod._ensure_moz_cookies_initialized(zt_conn)
        zt_conn.execute(
            "INSERT INTO moz_cookies (originAttributes, name, value, host, path, expiry, lastAccessed, creationTime, isSecure, isHttpOnly, inBrowserElement, sameSite, schemeMap, isPartitionedAttributeSet, updateTime) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
            ("^privateBrowsingId=1", "keep_priv", "still_here", ".github.com", "/", exp_ms, now_us + 99_000_000, now_us + 99_000_000, 1, 1, 0, 0, 2, 0, now_us + 99_000_000),
        )
        zt_conn.commit()
        zt_conn.close()

        rep_b2g = mod.run_universal_session_migration(bundle_data=b_multi, target_selector=str(zen_tgt))
        self.assertEqual([c.name for c in rep_b2g.created_containers], ["Work"])
        zt_ls, _ = mod.read_gecko_profile_local_storage(zen_tgt_p, use_cache=False)
        self.assertEqual(zt_ls[0]["https://github.com"]["acct"], "personal_ls")
        self.assertEqual(zt_ls[2]["https://github.com"]["acct"], "work_ls")
        zt_conn2 = sqlite3.connect(str(zen_tgt_p / "cookies.sqlite"))
        priv_kept = zt_conn2.execute("SELECT value FROM moz_cookies WHERE originAttributes='^privateBrowsingId=1' AND name='keep_priv'").fetchone()
        zt_conn2.close()
        self.assertIsNotNone(priv_kept)

        # Direct Gecko -> Chromium: cid=0 ("personal_ls") must win over cid=2 ("work_ls")!
        chr_tgt = self.root / "chr_tgt_v0211"
        (chr_tgt / "Default" / "Network").mkdir(parents=True, exist_ok=True)
        (chr_tgt / "Default" / "Preferences").write_text('{"profile":{"name":"Main"}}', encoding="utf-8")
        # Seed custom-port localhost:3000 cookie + Discord dbind cookie on Chromium target (BS11-11, 12, 13)
        cconn = sqlite3.connect(str(chr_tgt / "Default" / "Network" / "Cookies"))
        mod._ensure_chromium_cookies_initialized(cconn)
        c_chr = now_us + mod.CHROMIUM_EPOCH_OFFSET_US
        e_chr = c_chr + 3600 * 1_000_000
        with mod.EphemeralArcKeyVault(chr_tgt, explicit_passphrase=self.passphrase) as cv:
            enc_p = mod.encrypt_chromium_cookie_value(cv, ".github.com", "old_port_3000", db_version=24)
            enc_db = mod.encrypt_chromium_cookie_value(cv, ".discord.com", "stale_gecko_dbind", db_version=24)
        cconn.execute(
            "INSERT INTO cookies VALUES (?,?,?,?,?,?,?,?,?,?,?,1,1,1,1,2,3000,?,2,0)",
            (c_chr, ".github.com", "", "gh_sess", "", enc_p, "/", e_chr, 1, 1, c_chr, c_chr),
        )
        cconn.execute(
            "INSERT INTO cookies VALUES (?,?,?,?,?,?,?,?,?,?,?,1,1,1,1,2,443,?,2,0)",
            (c_chr + 1, ".discord.com", "", "dbind", "", enc_db, "/", e_chr, 1, 1, c_chr, c_chr),
        )
        cconn.commit()
        cconn.close()

        mod.run_universal_session_migration(
            source_selector=str(ff_src),
            target_selector=str(chr_tgt),
            conflict_policy="newer",
            target_explicit_passphrase=self.passphrase,
        )
        chr_ls, _ = mod.read_arc_profile_local_storage(chr_tgt / "Default", use_cache=False)
        self.assertEqual(chr_ls["https://github.com"]["acct"], "personal_ls")
        cconn2 = sqlite3.connect(str(chr_tgt / "Default" / "Network" / "Cookies"))
        port_row = cconn2.execute("SELECT source_port FROM cookies WHERE host_key='.github.com' AND name='gh_sess'").fetchone()
        cconn2.close()
        self.assertEqual(port_row[0], 3000)

        # LS-only filtered cross-engine migration (--no-cookies --domain discord.com) must STILL purge target dbind (BS11-13)!
        spec_dc = mod.build_gecko_origin_spec("https://discord.com", 0)
        assert spec_dc is not None
        mod.apply_local_storage_to_zen(
            ff_zp,
            [([(spec_dc, {"email_cache": '"u@example.com"'}, now_us)], mod.ProfileImportStats("d", "d", 0, "Default"))],
            conflict_policy="overwrite",
            source_engine="gecko",
            now_us=now_us,
        )
        mod.run_universal_session_migration(
            source_selector=str(ff_src),
            target_selector=str(chr_tgt),
            domain_filters=["discord.com"],
            include_cookies=False,
            include_local_storage=True,
            target_explicit_passphrase=self.passphrase,
        )
        cconn3 = sqlite3.connect(str(chr_tgt / "Default" / "Network" / "Cookies"))
        dbind_rem = cconn3.execute("SELECT COUNT(*) FROM cookies WHERE host_key='.discord.com' AND name='dbind'").fetchone()[0]
        cconn3.close()
        self.assertEqual(dbind_rem, 0)

        # 5. Firebase IDB conflict_policy="newer" updates older sq_path even right after LS stamps .metadata-v2 (BS11-05)
        zt_zp = mod.resolve_any_endpoint(str(zen_tgt), for_source=True).gecko_profiles[0]
        spec_fb = mod.build_gecko_origin_spec("https://app.example.com", 0)
        assert spec_fb is not None
        old_fb_rec = {"fbase_key": "firebase:authUser:k1", "value": {"uid": "old_u"}}
        new_fb_rec = {"fbase_key": "firebase:authUser:k1", "value": {"uid": "new_u"}}
        mod.apply_firebase_idb_to_zen(
            zt_zp,
            [([(spec_fb, {"firebase:authUser:k1": old_fb_rec}, now_us - 600_000_000)], mod.ProfileImportStats("z", "z", 0, "Default"))],
            conflict_policy="overwrite",
            now_us=now_us - 600_000_000,
        )
        # Age the existing Firebase sqlite file mtime to now - 600s, then write LS (stamping .metadata-v2 = now_us), then write newer IDB (now - 60s)!
        idb_files = list((zen_tgt_p / "storage" / "default" / spec_fb.dir_name / "idb").glob("*.sqlite"))
        self.assertEqual(len(idb_files), 1)
        old_sec = time.time() - 600
        os.utime(idb_files[0], (old_sec, old_sec))
        mod.apply_local_storage_to_zen(
            zt_zp,
            [([(spec_fb, {"k": "v"}, now_us - 60_000_000)], mod.ProfileImportStats("z", "z", 0, "Default"))],
            conflict_policy="newer",
            source_engine="chromium",
            now_us=now_us,
        )
        mod.apply_firebase_idb_to_zen(
            zt_zp,
            [([(spec_fb, {"firebase:authUser:k1": new_fb_rec}, int((time.time() - 60) * 1_000_000))], mod.ProfileImportStats("z", "z", 0, "Default"))],
            conflict_policy="newer",
            now_us=now_us,
        )
        fb_after, _ = mod.read_gecko_profile_firebase_auth(zen_tgt_p)
        self.assertEqual(fb_after[0]["https://app.example.com"]["firebase:authUser:k1"]["value"]["uid"], "new_u")

        # 6. HTTP Server: query-string routing, filtered /api/export on loaded bundle, Gecko /api/scan counts, & universal stale zen_profile fallback (BS11-15, 17, 18)
        srv, csrf_tok = mod.create_gui_http_server(arc_path=str(ff_src), zen_path=str(zen_tgt), port=0)
        th = threading.Thread(target=srv.serve_forever, daemon=True)
        th.start()
        try:
            u = f"http://127.0.0.1:{srv.server_address[1]}"
            # /api/scan?cachebust=1 -> Gecko source ck_cnt must be 2 (excluding privateBrowsingId=1!)
            sc_req = urllib.request.Request(
                u + "/api/scan?cachebust=1",
                data=b"{}",
                headers={"Content-Type": "application/json", "X-Arc2Zen-Token": csrf_tok},
                method="POST",
            )
            sc_res = json.loads(urllib.request.urlopen(sc_req, timeout=5).read().decode("utf-8"))
            self.assertEqual(sc_res["rows"][0]["total_rows"], 2)

            # /api/sites?v=2 with deleted zen_profile -> falls back cleanly instead of HTTP 400!
            st_req = urllib.request.Request(
                u + "/api/sites?v=2",
                data=json.dumps({"zen_profile": "/deleted/nonexistent/profile"}).encode("utf-8"),
                headers={"Content-Type": "application/json", "X-Arc2Zen-Token": csrf_tok},
                method="POST",
            )
            st_res = json.loads(urllib.request.urlopen(st_req, timeout=5).read().decode("utf-8"))
            self.assertTrue(len(st_res["sites"]) >= 1)

            # /api/export on loaded bundle filters down to ONLY selected_base_domains & strips WAF!
            loaded_bundle_in = {
                "format": "browser-sessions-bundle",
                "version": 1,
                "source": {"engine": "chromium", "browser_id": "helium"},
                "profiles": [
                    {
                        "id": "Default",
                        "label": "Main",
                        "cookies": [
                            {"host": ".github.com", "name": "user_session", "value": "ok", "path": "/", "expiry_ms": exp_ms, "is_secure": 1},
                            {"host": ".github.com", "name": "cf_clearance", "value": "waf", "path": "/", "expiry_ms": exp_ms, "is_secure": 1},
                            {"host": ".reddit.com", "name": "reddit_session", "value": "drop_me", "path": "/", "expiry_ms": exp_ms, "is_secure": 1},
                        ],
                        "local_storage": {
                            "https://github.com": {"gh": "1"},
                            "https://reddit.com": {"rd": "1"},
                        },
                    }
                ],
                "extensions": [
                    {"ext_key": "ext_keep", "name": "KeepExt", "source_profiles": ["Default"]},
                    {"ext_key": "ext_drop", "name": "DropExt", "source_profiles": ["Default"]},
                ],
            }
            exp_req = urllib.request.Request(
                u + "/api/export",
                data=json.dumps({
                    "bundle_data": loaded_bundle_in,
                    "selected_base_domains": ["github.com"],
                    "strip_waf_cookies": True,
                    "include_local_storage": True,
                    "include_extensions": True,
                    "selected_extension_ids": ["ext_keep"],
                }).encode("utf-8"),
                headers={"Content-Type": "application/json", "X-Arc2Zen-Token": csrf_tok},
                method="POST",
            )
            exp_res = json.loads(urllib.request.urlopen(exp_req, timeout=5).read().decode("utf-8"))["bundle"]
            p_exp = exp_res["profiles"][0]
            self.assertEqual([c["name"] for c in p_exp["cookies"]], ["user_session"])
            self.assertEqual(list(p_exp["local_storage"].keys()), ["https://github.com"])
            self.assertEqual([e["ext_key"] for e in exp_res["extensions"]], ["ext_keep"])
        finally:
            srv.shutdown()
            srv.server_close()

        # 7. Frontend JSC verification of #btnInvertVis with SSO (BS11-16)
        jsc_bin = Path("/System/Library/Frameworks/JavaScriptCore.framework/Versions/Current/Helpers/jsc")
        if not jsc_bin.is_file():
            return
        rendered = mod.GUI_TEMPLATE.replace("__CSRF_TOKEN__", json.dumps("tok-v0211")).replace("__TOOL_VERSION__", mod.TOOL_VERSION)
        scripts = re.findall(r"<script\b[^>]*>(.*?)</script>", rendered, flags=re.S | re.I)
        main_js = scripts[-1]
        id_tags = re.findall(r"<([a-zA-Z0-9]+)\b[^>]*\bid=\"([^\"]+)\"[^>]*>", rendered)

        harness_v0211 = f"""
const __ID_TAGS__ = {json.dumps(id_tags)};
const __MAIN_JS__ = {json.dumps(main_js)};
function makeStorage() {{
  const m = Object.create(null);
  return {{
    getItem: function(k) {{ return Object.prototype.hasOwnProperty.call(m, k) ? m[k] : null; }},
    setItem: function(k, v) {{ m[String(k)] = String(v); }},
    removeItem: function(k) {{ delete m[String(k)]; }}
  }};
}}
const byId = Object.create(null);
function makeEl(tag, id) {{
  const listeners = Object.create(null), attrs = Object.create(null), set = new Set();
  const el = {{
    tagName: String(tag || "DIV").toUpperCase(), id: id || "", hidden: false, disabled: false, checked: true,
    textContent: "", title: "", dataset: Object.create(null), style: Object.create(null), children: [],
    classList: {{
      add: function() {{ for (let i = 0; i < arguments.length; i++) set.add(String(arguments[i])); }},
      remove: function() {{ for (let i = 0; i < arguments.length; i++) set.delete(String(arguments[i])); }},
      toggle: function(c, f) {{ const n = f === undefined ? !set.has(c) : Boolean(f); if (n) set.add(c); else set.delete(c); return n; }},
      contains: function(c) {{ return set.has(c); }}
    }},
    _innerHTML: "", _value: "",
    set innerHTML(v) {{
      this._innerHTML = String(v == null ? "" : v);
      this.children = [];
      const cbM = /class="profCheck"\\s+value="([^"]*)"/.exec(this._innerHTML);
      if (cbM) {{ const cb = makeEl("INPUT", ""); cb._value = cbM[1]; cb.checked = true; this._profCb = cb; this.children.push(cb); }}
    }},
    get innerHTML() {{ return this._innerHTML; }},
    appendChild: function(c) {{ this.children.push(c); return c; }},
    remove: function() {{}}, click: function() {{ this.dispatchEvent({{ type: "click", target: this }}); }},
    focus: function() {{}}, blur: function() {{}}, scrollIntoView: function() {{}},
    setAttribute: function(k, v) {{ attrs[k] = String(v); }}, getAttribute: function(k) {{ return attrs[k] || null; }},
    addEventListener: function(t, f) {{ (listeners[t] = listeners[t] || []).push(f); }},
    dispatchEvent: function(ev) {{ const e = ev || {{}}; if (!e.target) e.target = this; e.stopPropagation = function() {{}}; e.preventDefault = function() {{}}; (listeners[e.type] || []).forEach(function(fn) {{ fn.call(el, e); }}); }},
    querySelector: function() {{ return this._profCb || null; }}, closest: function() {{ return null; }},
    get options() {{ return this.tagName === "SELECT" ? this.children : undefined; }},
    get selectedIndex() {{ return 0; }},
    get value() {{ return this._value; }}, set value(v) {{ this._value = String(v == null ? "" : v); }}
  }};
  if (id) byId[id] = el;
  return el;
}}
__ID_TAGS__.forEach(function(p) {{
  const el = makeEl(p[0], p[1]);
  if (p[1] === "siteSort" || p[1] === "extSort") el._value = "alpha";
  if (p[1] === "siteSearch" || p[1] === "extSearch") el._value = "";
}});
const document = {{
  documentElement: makeEl("HTML", ""), body: makeEl("BODY", ""), activeElement: makeEl("BODY", ""),
  createElement: function(t) {{ return makeEl(t, ""); }},
  getElementById: function(id) {{ return byId[id]; }},
  querySelectorAll: function(sel) {{
    if (sel === ".profCheck" || sel === ".profCheck:checked") {{
      return (byId["profilesStrip"].children || []).map(function(c) {{ return c._profCb; }}).filter(Boolean);
    }}
    return [];
  }},
  addEventListener: function() {{}}
}};
function fetch(path) {{
  if (path === "/api/scan") return Promise.resolve({{ ok: true, status: 200, text: function() {{ return Promise.resolve(JSON.stringify({{ viewer_browser_id: "zen", source_browsers: [{{ id: "helium", name: "Helium", engine: "chromium" }}], target_browsers: [{{ id: "zen", name: "Zen", engine: "gecko" }}], selected_source_id: "helium", selected_source_name: "Helium", selected_target_id: "zen", selected_target_name: "Zen", selected_zen_path: "/z", zen_running: false, zen_profiles: [{{ name: "Default", path: "/z", schema_version: 16, running: false }}], rows: [{{ dir_name: "Default", display_name: "Default", spaces: [], total_rows: 2, encrypted_rows: 2, ls_origins_count: 0, ls_keys_count: 0, user_context_id: 0, container_name: "Default", match_reason: "m", needs_creation: false }}] }})); }} }});
  if (path === "/api/sites") return Promise.resolve({{ ok: true, status: 200, text: function() {{ return Promise.resolve(JSON.stringify({{ sites: [
    {{ base_domain: "google.com", has_auth_signal: true, is_tracker_domain: false, non_waf_unpart_persistent_count: 2, sso_linked_domains: ["youtube.com"] }},
    {{ base_domain: "youtube.com", has_auth_signal: false, is_tracker_domain: false, non_waf_unpart_persistent_count: 1, sso_linked_domains: ["google.com"] }}
  ] }})); }} }});
  return Promise.resolve({{ ok: true, status: 200, text: function() {{ return Promise.resolve(JSON.stringify({{ extensions: [] }})); }} }});
}}
const fn = new Function(
  "window", "document", "localStorage", "sessionStorage", "navigator", "fetch", "setTimeout", "clearTimeout", "URL", "Blob", "FileReader", "TextDecoder",
  __MAIN_JS__ + "\\nreturn {{ setSel: function(arr) {{ selectedDomains = new Set(arr); renderSitesTable(); }}, getSel: function() {{ return Array.from(selectedDomains).sort(); }} }};"
);
const geekStore19 = makeStorage();
geekStore19.setItem("bs_workbench_prefs_v1", '{{"ui_mode":"geek"}}');
const hooks = fn({{ innerWidth: 1440, innerHeight: 900, location: {{ search: "", pathname: "/", hash: "" }}, history: {{ replaceState: function() {{}} }} }}, document, geekStore19, makeStorage(), {{}}, fetch, function() {{ return 1; }}, function() {{}}, {{}}, function() {{}}, function() {{}}, function() {{}});
(async function() {{
  for (let i = 0; i < 15; i++) await Promise.resolve();
  // Select ONLY google.com (youtube.com unselected) while autoLinkSso is checked, then click #btnInvertVis!
  hooks.setSel(["google.com"]);
  byId["autoLinkSso"].checked = true;
  byId["btnInvertVis"].click();
  const res = hooks.getSel();
  if (JSON.stringify(res) !== JSON.stringify(["youtube.com"])) {{
    throw new Error("Expected ['youtube.com'] after invert, got " + JSON.stringify(res));
  }}
  print("JSC_V0211_INVERT_SSO_OK");
}})().catch(function(e) {{ print("ERR: " + e); throw e; }});
"""
        jsc_res = subprocess.run([str(jsc_bin), "-e", harness_v0211], capture_output=True, text=True, timeout=15)
        self.assertEqual(jsc_res.returncode, 0, f"JSC v0.2.11 failed: {jsc_res.stdout}\\n{jsc_res.stderr}")
        self.assertIn("JSC_V0211_INVERT_SSO_OK", jsc_res.stdout)

    def test_20_v0212_rebinding_psb_dos_spidermonkey_sc_atomic_rollback_tracker_leak_and_ext_newer(self) -> None:
        import os
        import re
        import subprocess
        import threading
        import urllib.error
        import urllib.request
        import zipfile

        # 1. PSB PBKDF2 upper-bound DoS guard
        valid_psb = mod.serialize_session_bundle_bytes({"format": "browser-sessions-bundle", "version": 2, "profiles": []}, passphrase="secret")
        malicious_psb = mod.PSB_MAGIC + struct.pack(">I", 0xFFFFFFFF) + valid_psb[10:]
        t0 = time.monotonic()
        with self.assertRaises(mod.MigrationError) as psb_ctx:
            mod.deserialize_session_bundle_bytes(malicious_psb, passphrase="secret")
        self.assertEqual(psb_ctx.exception.code, "bundle_corrupt")
        self.assertLess(time.monotonic() - t0, 0.2)

        # 2. SpiderMonkey Structured Clone v9: ARRAY_OBJECT string key, DATE/MAP/BACKREF & BIGINT
        def _sm_str(s: str) -> bytes:
            b = s.encode("latin-1")
            return struct.pack("<II", 0x80000000 | len(b), mod.SCTAG_STRING) + b + (b"\x00" * ((-len(b)) & 7))

        sc_buf = bytearray()
        sc_buf += struct.pack("<II", (9 << 16) | 1, mod.SCTAG_HEADER)
        sc_buf += struct.pack("<II", 0, mod.SCTAG_OBJECT_OBJECT)
        sc_buf += _sm_str("d") + struct.pack("<II", 0, 0xFFFF0005) + struct.pack("<d", 1700000000000.0)
        sc_buf += _sm_str("arr") + struct.pack("<II", 1, mod.SCTAG_ARRAY_OBJECT)
        sc_buf += _sm_str("meta") + struct.pack("<II", 99, mod.SCTAG_INT32)
        sc_buf += struct.pack("<II", 0, mod.SCTAG_INT32) + _sm_str("ok_elem")
        sc_buf += struct.pack("<II", 0, mod.SCTAG_END_OF_KEYS)
        sc_buf += _sm_str("arr_ref") + struct.pack("<II", 2, 0xFFFF000D)
        sc_buf += _sm_str("big") + struct.pack("<II", 0x80000000 | 2, 0xFFFF001D) + struct.pack("<QQ", 5, 1)
        sc_buf += _sm_str("mp") + struct.pack("<II", 0, 0xFFFF0011) + _sm_str("k") + struct.pack("<II", 7, mod.SCTAG_INT32) + struct.pack("<II", 0, mod.SCTAG_END_OF_KEYS)
        sc_buf += struct.pack("<II", 0, mod.SCTAG_END_OF_KEYS)

        dec_sc = mod.decode_spidermonkey_structured_clone(bytes(sc_buf))
        self.assertEqual(dec_sc["d"], 1700000000000)
        self.assertEqual(dec_sc["arr"], ["ok_elem"])
        self.assertEqual(dec_sc["arr_ref"], ["ok_elem"])
        self.assertEqual(dec_sc["big"], -((1 << 64) + 5))
        self.assertEqual(dec_sc["mp"], {"k": 7})

        # 3. Snappy framed CRC-32C / magic + Gecko IDB NaN key guard + V8 truncation ValueError
        with self.assertRaises(ValueError):
            mod.decompress_snappy_framed(b"\xff\x06\x00\x00BADMAG")
        raw_payload = b"hello snappy framed"
        good_crc = mod.leveldb_masked_crc32c(raw_payload)
        good_frame = b"\xff\x06\x00\x00sNaPpY" + bytes([0x01, (len(raw_payload) + 4) & 0xFF, 0, 0]) + struct.pack("<I", good_crc) + raw_payload
        self.assertEqual(mod.decompress_snappy_framed(good_frame), raw_payload)
        with self.assertRaises(ValueError):
            mod.decompress_snappy_framed(good_frame[:14] + struct.pack("<I", good_crc ^ 0x12345678) + raw_payload)
        nan_bits = struct.unpack(">Q", struct.pack(">d", float("nan")))[0] ^ 0x8000000000000000
        self.assertIsNone(mod.decode_gecko_idb_key(b"\x10" + struct.pack(">Q", nan_bits)))
        with self.assertRaises(ValueError):
            mod.decode_blink_v8_serialized_value(b"\xff\x0fo")
        with self.assertRaises(ValueError):
            mod.decode_blink_v8_serialized_value(b"\xff\x0f^\x05")

        # 4. Path traversal & symlink guards + per-row Gecko ext config + LSNG unknown compression_type skip
        self.assertEqual(mod._norm_zip_rel_path("../../etc/passwd"), "")
        self.assertEqual(mod._norm_zip_rel_path("./bg/sw.js"), "bg/sw.js")
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            outside_secret = td_p / "outside_secret.txt"
            outside_secret.write_text("TOP_SECRET", encoding="utf-8")
            ext_src = td_p / "unpacked_ext"
            ext_src.mkdir()
            (ext_src / "manifest.json").write_text(
                json.dumps({"manifest_version": 3, "name": "SymExt", "version": "1.0.0", "background": {"service_worker": "../outside_secret.txt"}}),
                encoding="utf-8",
            )
            (ext_src / "ok.js").write_text("console.log(1);", encoding="utf-8")
            os.symlink(outside_secret, ext_src / "leak.js")
            out_xpi = td_p / "out.xpi"
            self.assertTrue(mod._package_unpacked_dir_as_xpi(ext_src, "symext@test", out_xpi))
            with zipfile.ZipFile(out_xpi, "r") as zf:
                self.assertIn("ok.js", zf.namelist())
                self.assertNotIn("leak.js", zf.namelist())
            with self.assertRaises(mod.MigrationError):
                mod._resolve_safe_subpath(ext_src, "../outside_secret.txt")
            with self.assertRaises(mod.MigrationError):
                mod._resolve_safe_subpath(ext_src, "leak.js")

            gp_dir = td_p / "gprof"
            gp_dir.mkdir()
            uid_t = "11111111-2222-3333-4444-555555555555"
            (gp_dir / "prefs.js").write_text(f'user_pref("extensions.webextensions.uuids", "{{\"addon@test\":\"{uid_t}\"}}");\n', encoding="utf-8")
            idb_d = gp_dir / "storage" / "default" / f"moz-extension+++{uid_t}^userContextId=4294967295" / "idb"
            idb_d.mkdir(parents=True)
            c_sl = sqlite3.connect(str(idb_d / "3647222921wleabcEoxlt-eengsairo.sqlite"))
            c_sl.executescript("CREATE TABLE object_data (object_store_id INTEGER, key BLOB, file_ids TEXT, data BLOB);")
            c_sl.execute("INSERT INTO object_data VALUES (1, ?, NULL, ?)", (mod.encode_gecko_idb_key("a_corrupt"), b"NOT_SNAPPY_DATA"))
            c_sl.execute("INSERT INTO object_data VALUES (1, ?, NULL, ?)", (mod.encode_gecko_idb_key("z_valid"), mod.snappy_compress(mod.encode_spidermonkey_structured_clone({"kept": True}))))
            c_sl.commit()
            c_sl.close()
            cfg_res = mod.read_gecko_extension_config(gp_dir, "addon@test", uid_t)
            self.assertEqual(cfg_res["storage_local"], {"z_valid": {"kept": True}})
            self.assertGreater(cfg_res["config_mtime_us"], 0)

            ls_dir = gp_dir / "storage" / "default" / "https+++example.com" / "ls"
            ls_dir.mkdir(parents=True)
            c_ls = sqlite3.connect(str(ls_dir / "data.sqlite"))
            c_ls.executescript("CREATE TABLE data (key TEXT PRIMARY KEY, utf16_length INTEGER, conversion_type INTEGER, compression_type INTEGER, last_access_time INTEGER, value BLOB);")
            c_ls.execute("INSERT INTO data VALUES ('good_k', 2, 1, 0, 0, ?)", (b"ok",))
            c_ls.execute("INSERT INTO data VALUES ('zstd_k', 9, 1, 2, 0, ?)", (b"\x28\xb5\x2f\xfdGARBAGE",))
            c_ls.commit()
            c_ls.close()
            ls_map, _ = mod.read_gecko_profile_local_storage(gp_dir, use_cache=False)
            self.assertEqual(ls_map[0]["https://example.com"], {"good_k": "ok"})

        # 4b. Chromium 7-tuple duplicate rowid dedup + Extension newer timestamp guard + Automatic rollback on mid-flight exception
        with tempfile.TemporaryDirectory() as td_extra:
            td_e = Path(td_extra)
            # Chromium duplicate (host_key, top_frame_site_key, name, path) across different source_port rows
            chr_p = td_e / "ChrProf"
            (chr_p / "Network").mkdir(parents=True)
            ck_db = chr_p / "Network" / "Cookies"
            c_ck = sqlite3.connect(str(ck_db))
            mod._ensure_chromium_cookies_initialized(c_ck)
            c_ck.execute(
                "INSERT INTO cookies (creation_utc, host_key, top_frame_site_key, name, value, encrypted_value, path, expires_utc, is_secure, is_httponly, last_access_utc, has_expires, is_persistent, priority, samesite, source_scheme, source_port, last_update_utc, source_type, has_cross_site_ancestor) VALUES (100, '.dup.example.com', '', 'sid', '', X'', '/', 0, 1, 1, 100, 0, 0, 1, -1, 2, 443, 100, 0, 0)"
            )
            c_ck.execute(
                "INSERT INTO cookies (creation_utc, host_key, top_frame_site_key, name, value, encrypted_value, path, expires_utc, is_secure, is_httponly, last_access_utc, has_expires, is_persistent, priority, samesite, source_scheme, source_port, last_update_utc, source_type, has_cross_site_ancestor) VALUES (200, '.dup.example.com', '', 'sid', '', X'', '/', 0, 1, 1, 200, 0, 0, 1, -1, 2, 8443, 200, 0, 0)"
            )
            c_ck.commit()
            c_ck.close()
            vault_dummy = mod.EphemeralArcKeyVault(chr_p, explicit_passphrase="testpass")
            inc_c = mod.ConvertedCookie(
                origin_attributes="", name="sid", value="fresh", host=".dup.example.com", base_domain="example.com",
                path="/", expiry_sec=int(time.time()) + 3600, expiry_ms=(int(time.time()) + 3600) * 1000,
                last_accessed_us=int(time.time() * 1_000_000), creation_time_us=int(time.time() * 1_000_000),
                update_time_us=int(time.time() * 1_000_000), is_secure=1, is_httponly=1,
                same_site_modern=mod.GECKO_SAMESITE_UNSET, same_site_legacy=1, raw_same_site=0, scheme_map=2,
                is_partitioned=0, source_profile="Default",
            )
            st_dup = mod.ProfileImportStats("Default", "Default", 0, "Default")
            c_w = sqlite3.connect(str(ck_db))
            mod._write_or_sim_chromium_cookies(c_w, [([inc_c], st_dup)], vault_dummy, conflict_policy="overwrite", db_version=24, write=True)
            c_w.close()
            c_chk = sqlite3.connect(str(ck_db))
            rows_after = c_chk.execute("SELECT source_port FROM cookies WHERE host_key='.dup.example.com' AND name='sid'").fetchall()
            c_chk.close()
            self.assertEqual(rows_after, [(8443,)])

            # Automatic rollback on mid-flight exception in run_universal_session_migration (Gecko target)
            zen_root = td_e / "ZenRoot"
            z_prof_d = zen_root / "Profiles" / "abc.Default"
            z_prof_d.mkdir(parents=True)
            (zen_root / "profiles.ini").write_text("[Profile0]\nName=Default\nIsRelative=1\nPath=Profiles/abc.Default\nDefault=1\n", encoding="utf-8")
            z_ck = sqlite3.connect(str(z_prof_d / "cookies.sqlite"))
            z_ck.executescript("PRAGMA user_version = 17; CREATE TABLE moz_cookies (id INTEGER PRIMARY KEY, originAttributes TEXT NOT NULL DEFAULT '', name TEXT, value TEXT, host TEXT, path TEXT, expiry INTEGER, lastAccessed INTEGER, creationTime INTEGER, isSecure INTEGER, isHttpOnly INTEGER, inBrowserElement INTEGER DEFAULT 0, sameSite INTEGER DEFAULT 0, rawSameSite INTEGER DEFAULT 0, schemeMap INTEGER DEFAULT 0, isPartitionedAttributeSet INTEGER DEFAULT 0, updateTime INTEGER DEFAULT 0, CONSTRAINT moz_uniqueid UNIQUE (name, host, path, originAttributes));")
            z_ck.execute("INSERT INTO moz_cookies (originAttributes, name, value, host, path, expiry, lastAccessed, creationTime, isSecure, isHttpOnly, updateTime) VALUES ('', 'keep_me', 'orig', '.keep.example', '/', 9999999999999, 1, 1, 1, 1, 1)")
            z_ck.commit()
            z_ck.close()
            b_fail = {
                "format": "browser-sessions-bundle", "version": 2, "source": {"browser_id": "chrome", "engine": "chromium"},
                "exported_at": "2026-12-21T00:00:00Z",
                "profiles": [{"id": "Default", "label": "Default", "cookies": [{"host": ".keep.example", "name": "keep_me", "value": "mutated", "path": "/", "expiry_ms": int(time.time() * 1000) + 3600_000, "is_secure": 1, "is_httponly": 1}], "local_storage": {}}],
            }
            orig_fn = mod.ensure_gecko_discord_persistent_permissions
            def _boom(*a, **kw):
                raise RuntimeError("simulated mid-flight crash")
            mod.ensure_gecko_discord_persistent_permissions = _boom
            try:
                with self.assertRaises(RuntimeError):
                    mod.run_universal_session_migration(source_selector=None, target_selector=str(zen_root), bundle_data=b_fail, dry_run=False, quit_target=False, relaunch_target=False)
            finally:
                mod.ensure_gecko_discord_persistent_permissions = orig_fn
            z_chk = sqlite3.connect(str(z_prof_d / "cookies.sqlite"))
            val_restored = z_chk.execute("SELECT value FROM moz_cookies WHERE name='keep_me'").fetchone()[0]
            z_chk.close()
            self.assertEqual(val_restored, "orig")

        # 5. HTTP DNS Rebinding / Origin / Sec-Fetch-Site / strict Base64 / extensions-only export & CLI --from-bundle
        srv, tok = mod.create_gui_http_server(port=0)
        srv_port = int(srv.server_address[1])
        th = threading.Thread(target=srv.serve_forever, daemon=True)
        th.start()
        try:
            base_u = f"http://127.0.0.1:{srv_port}"
            for bad_req in [
                urllib.request.Request(base_u + "/", headers={"Host": f"evil.rebind.tld:{srv_port}"}),
                urllib.request.Request(base_u + "/api/decode_bundle", data=b"{}", method="POST", headers={"Content-Type": "application/json", "X-C2F-Token": tok, "Origin": "https://evil.example"}),
                urllib.request.Request(base_u + "/api/decode_bundle", data=b"{}", method="POST", headers={"Content-Type": "application/json", "X-C2F-Token": tok, "Sec-Fetch-Site": "cross-site"}),
            ]:
                with self.assertRaises(urllib.error.HTTPError) as h_err:
                    urllib.request.urlopen(bad_req, timeout=3)
                self.assertEqual(h_err.exception.code, 403)

            req_bad_b64 = urllib.request.Request(
                base_u + "/api/decode_bundle",
                data=json.dumps({"raw_b64": "%%%NOT_BASE64%%%"}).encode("utf-8"),
                method="POST",
                headers={"Content-Type": "application/json", "X-C2F-Token": tok},
            )
            with self.assertRaises(urllib.error.HTTPError) as b64_err:
                urllib.request.urlopen(req_bad_b64, timeout=3)
            self.assertEqual(b64_err.exception.code, 400)

            sample_bundle = {
                "format": "browser-sessions-bundle",
                "version": 2,
                "source": {"browser_id": "zen", "engine": "gecko"},
                "exported_at": "2026-12-21T00:00:00Z",
                "profiles": [{
                    "id": "Default",
                    "label": "Default",
                    "cookies": [{"host": ".github.com", "name": "user_session", "value": "abc", "path": "/", "expiry_ms": int(time.time() * 1000) + 3600_000, "is_secure": 1, "is_httponly": 1}],
                    "local_storage": {"https://app.example.com": {"auth_token": "jwt123"}},
                }],
                "extensions": [{"ext_key": "uBlock0@raymondhill.net", "source_id": "uBlock0@raymondhill.net", "source_engine": "gecko", "name": "uBlock", "version": "1.0", "storage_local": {"k": 1}}],
            }
            cat_b = mod.scan_any_site_catalog(None, bundle_data=sample_bundle)
            ls_only_entry = next(e for e in cat_b if e.base_domain == "example.com")
            self.assertGreater(ls_only_entry.last_active_ms, 0)

            with tempfile.TemporaryDirectory() as td_cli:
                in_b = Path(td_cli) / "in.json"
                out_b = Path(td_cli) / "out.json"
                in_b.write_text(json.dumps(sample_bundle), encoding="utf-8")
                self.assertEqual(mod.main(["--from-bundle", str(in_b), "export", "-o", str(out_b), "--domain", "github.com"]), 0)
                out_obj = json.loads(out_b.read_text(encoding="utf-8"))
                self.assertEqual(len(out_obj["profiles"][0]["cookies"]), 1)
                self.assertEqual(out_obj["profiles"][0]["local_storage"], {})
                self.assertNotEqual(mod.main(["--from-bundle", str(in_b), "scan"]), 0)

            req_exp_no_ck = urllib.request.Request(
                base_u + "/api/export",
                data=json.dumps({
                    "bundle_data": sample_bundle,
                    "selected_base_domains": [],
                    "include_cookies": False,
                    "include_local_storage": False,
                    "include_extensions": True,
                    "selected_extension_ids": ["uBlock0@raymondhill.net"],
                }).encode("utf-8"),
                method="POST",
                headers={"Content-Type": "application/json", "X-C2F-Token": tok},
            )
            with urllib.request.urlopen(req_exp_no_ck, timeout=3) as exp_resp:
                exp_obj = json.loads(exp_resp.read().decode("utf-8"))
            self.assertEqual(exp_obj["bundle"]["profiles"], [])
            self.assertEqual(len(exp_obj["bundle"]["extensions"]), 1)
        finally:
            srv.shutdown()
            srv.server_close()

        # 6. Launcher .command port reuse & JSC hidden-tracker exclusion + ext-only export test
        cmd_txt = (Path(__file__).resolve().parent / "启动可视化站点迁移面板.command").read_text(encoding="utf-8")
        self.assertIn("--port 18924", cmd_txt)

        jsc_bin = Path("/System/Library/Frameworks/JavaScriptCore.framework/Versions/Current/Helpers/jsc")
        if not jsc_bin.is_file():
            return
        rendered = mod.GUI_TEMPLATE.replace("__CSRF_TOKEN__", json.dumps("tok-v0212")).replace("__TOOL_VERSION__", mod.TOOL_VERSION)
        scripts = re.findall(r"<script\b[^>]*>(.*?)</script>", rendered, flags=re.S | re.I)
        main_js = scripts[-1]
        id_tags = re.findall(r"<([a-zA-Z0-9]+)\b[^>]*\bid=\"([^\"]+)\"[^>]*>", rendered)
        harness_v0212 = f"""
const __ID_TAGS__ = {json.dumps(id_tags)};
const __MAIN_JS__ = {json.dumps(main_js)};
function makeStorage() {{
  const m = Object.create(null);
  return {{
    getItem: function(k) {{ return Object.prototype.hasOwnProperty.call(m, k) ? m[k] : null; }},
    setItem: function(k, v) {{ m[String(k)] = String(v); }},
    removeItem: function(k) {{ delete m[String(k)]; }}
  }};
}}
const byId = Object.create(null);
function makeEl(tag, id) {{
  const listeners = Object.create(null), attrs = Object.create(null), set = new Set();
  const el = {{
    tagName: String(tag || "DIV").toUpperCase(), id: id || "", hidden: false, disabled: false, checked: true,
    textContent: "", title: "", dataset: Object.create(null), style: Object.create(null), children: [],
    classList: {{
      add: function() {{ for (let i = 0; i < arguments.length; i++) set.add(String(arguments[i])); }},
      remove: function() {{ for (let i = 0; i < arguments.length; i++) set.delete(String(arguments[i])); }},
      toggle: function(c, f) {{ const n = f === undefined ? !set.has(c) : Boolean(f); if (n) set.add(c); else set.delete(c); return n; }},
      contains: function(c) {{ return set.has(c); }}
    }},
    _innerHTML: "", _value: "",
    set innerHTML(v) {{
      this._innerHTML = String(v == null ? "" : v);
      this.children = [];
      const cbM = /class="profCheck"\\s+value="([^"]*)"/.exec(this._innerHTML);
      if (cbM) {{ const cb = makeEl("INPUT", ""); cb._value = cbM[1]; cb.checked = true; this._profCb = cb; this.children.push(cb); }}
    }},
    get innerHTML() {{ return this._innerHTML; }},
    appendChild: function(c) {{ this.children.push(c); return c; }},
    remove: function() {{}}, click: function() {{ this.dispatchEvent({{ type: "click", target: this }}); }},
    focus: function() {{}}, blur: function() {{}}, scrollIntoView: function() {{}},
    setAttribute: function(k, v) {{ attrs[k] = String(v); }}, getAttribute: function(k) {{ return attrs[k] || null; }},
    addEventListener: function(t, f) {{ (listeners[t] = listeners[t] || []).push(f); }},
    dispatchEvent: function(ev) {{ const e = ev || {{}}; if (!e.target) e.target = this; e.stopPropagation = function() {{}}; e.preventDefault = function() {{}}; (listeners[e.type] || []).forEach(function(fn) {{ fn.call(el, e); }}); }},
    querySelector: function() {{ return this._profCb || null; }}, closest: function() {{ return null; }},
    get options() {{ return this.tagName === "SELECT" ? this.children : undefined; }},
    get selectedIndex() {{ return 0; }},
    get value() {{ return this._value; }}, set value(v) {{ this._value = String(v == null ? "" : v); }}
  }};
  if (id) byId[id] = el;
  return el;
}}
__ID_TAGS__.forEach(function(p) {{
  const el = makeEl(p[0], p[1]);
  if (p[1] === "siteSort" || p[1] === "extSort") el._value = "alpha";
  if (p[1] === "siteSearch" || p[1] === "extSearch") el._value = "";
}});
const document = {{
  documentElement: makeEl("HTML", ""), body: makeEl("BODY", ""), activeElement: makeEl("BODY", ""),
  createElement: function(t) {{ return makeEl(t, ""); }},
  getElementById: function(id) {{ return byId[id]; }},
  querySelectorAll: function(sel) {{
    if (sel.indexOf(".profCheck") >= 0) return (byId["profilesStrip"].children || []).map(function(c) {{ return c._profCb; }}).filter(Boolean);
    return [];
  }},
  addEventListener: function() {{}}
}};
let lastExportBody = null;
function fetch(url, opts) {{
  if (url === "/api/scan") return Promise.resolve({{ ok: true, status: 200, text: function() {{ return Promise.resolve(JSON.stringify({{
    viewer_browser_id: "zen",
    source_browsers: [{{ id: "helium", name: "Helium", engine: "chromium" }}],
    target_browsers: [{{ id: "zen", name: "Zen", engine: "gecko" }}],
    selected_source_id: "helium", selected_source_name: "Helium",
    selected_target_id: "zen", selected_target_name: "Zen",
    selected_zen_path: "/z", zen_running: false,
    zen_profiles: [{{ name: "Default", path: "/z", schema_version: 16, running: false }}],
    rows: [{{ dir_name: "Default", display_name: "Default", spaces: [], total_rows: 3, encrypted_rows: 3, ls_origins_count: 0, ls_keys_count: 0, user_context_id: 0, container_name: "Default", match_reason: "m", needs_creation: false }}]
  }})); }} }});
  if (url === "/api/sites") return Promise.resolve({{ ok: true, status: 200, text: function() {{ return Promise.resolve(JSON.stringify({{ sites: [
    {{ base_domain: "github.com", has_auth_signal: true, is_tracker_domain: false, non_waf_unpart_persistent_count: 2, sso_linked_domains: ["doubleclick.net"] }},
    {{ base_domain: "doubleclick.net", has_auth_signal: false, is_tracker_domain: true, non_waf_unpart_persistent_count: 1, sso_linked_domains: [] }}
  ] }})); }} }});
  if (url === "/api/extensions") return Promise.resolve({{ ok: true, status: 200, text: function() {{ return Promise.resolve(JSON.stringify({{ extensions: [
    {{ ext_key: "ext1", name: "Ext1", version: "1.0", enabled: true, can_migrate: true }}
  ] }})); }} }});
  if (url === "/api/export") {{
    lastExportBody = JSON.parse(opts.body);
    return Promise.resolve({{ ok: true, status: 200, text: function() {{ return Promise.resolve(JSON.stringify({{ bundle: {{ profiles: [] }}, filename: "out.json" }})); }} }});
  }}
  return Promise.resolve({{ ok: true, status: 200, text: function() {{ return Promise.resolve("{{}}"); }} }});
}}
const fn = new Function(
  "window", "document", "localStorage", "sessionStorage", "navigator", "fetch", "setTimeout", "clearTimeout", "URL", "Blob", "FileReader", "TextDecoder",
  __MAIN_JS__ + "\\nreturn {{ setSel: function(a) {{ selectedDomains = new Set(a); updateSummaryBar(); }}, setExts: function(a) {{ selectedExtIds = new Set(a); }}, toggleSso: function(b, c) {{ toggleDomainWithSso(b, c); }}, getSel: function() {{ return Array.from(selectedDomains).sort(); }} }};"
);
const geekStore20 = makeStorage();
geekStore20.setItem("bs_workbench_prefs_v1", '{{"ui_mode":"geek"}}');
const hooks = fn({{ innerWidth: 1440, innerHeight: 900, location: {{ search: "", pathname: "/", hash: "" }}, history: {{ replaceState: function() {{}} }} }}, document, geekStore20, makeStorage(), {{}}, fetch, function() {{ return 1; }}, function() {{}}, {{ createObjectURL: function() {{ return "blob:1"; }}, revokeObjectURL: function() {{}} }}, function() {{}}, function() {{}}, function() {{}});
(async function() {{
  for (let i = 0; i < 80; i++) await Promise.resolve();
  hooks.setSel([]);
  byId["hideTrackers"].checked = true;
  byId["autoLinkSso"].checked = true;
  hooks.toggleSso("github.com", true);
  if (JSON.stringify(hooks.getSel()) !== JSON.stringify(["github.com"])) {{
    throw new Error("toggleDomainWithSso added hidden tracker: " + JSON.stringify(hooks.getSel()));
  }}
  hooks.setSel(["github.com", "doubleclick.net"]);
  hooks.setExts(["ext1"]);
  byId["includeExtensions"].checked = true;
  byId["btnExport"].click();
  for (let i = 0; i < 40; i++) await Promise.resolve();
  if (!lastExportBody || JSON.stringify(lastExportBody.selected_base_domains) !== JSON.stringify(["github.com"])) {{
    throw new Error("Hidden tracker leaked into export: " + JSON.stringify(lastExportBody));
  }}
  if (lastExportBody.include_cookies !== true) throw new Error("Expected include_cookies=true");
  hooks.setSel([]);
  byId["btnExport"].click();
  for (let i = 0; i < 40; i++) await Promise.resolve();
  if (lastExportBody.include_cookies !== false) throw new Error("Expected include_cookies=false for ext-only export");
  print("JSC_V0212_TRACKER_AND_EXPORT_OK");
}})().catch(function(e) {{ print("ERR: " + e); throw e; }});
"""
        jsc_r = subprocess.run([str(jsc_bin), "-e", harness_v0212], capture_output=True, text=True, timeout=15)
        self.assertEqual(jsc_r.returncode, 0, f"JSC v0.2.12 failed: {{jsc_r.stdout}}\n{{jsc_r.stderr}}")
        self.assertIn("JSC_V0212_TRACKER_AND_EXPORT_OK", jsc_r.stdout)



    def test_21_v0213_multicontainer_cookie_cohorts_surrogates_open_target_idb_merge_amo_and_cache2(self) -> None:
        # 1. BS13-01: Multi-container Gecko/Bundle -> Gecko cookie cohort isolation
        with tempfile.TemporaryDirectory() as td:
            zp_dir = Path(td) / "zen_mc"
            zp_dir.mkdir()
            cdb = zp_dir / "cookies.sqlite"
            now_us = int(time.time() * 1_000_000)
            exp_ms = (now_us // 1000) + 86400 * 1000
            conn = sqlite3.connect(str(cdb))
            conn.execute(
                """CREATE TABLE moz_cookies (
                    id INTEGER PRIMARY KEY, originAttributes TEXT NOT NULL DEFAULT '',
                    name TEXT, value TEXT, host TEXT, path TEXT, expiry INTEGER,
                    lastAccessed INTEGER, creationTime INTEGER, isSecure INTEGER,
                    isHttpOnly INTEGER, inBrowserElement INTEGER DEFAULT 0,
                    sameSite INTEGER DEFAULT 0, rawSameSite INTEGER DEFAULT 0,
                    schemeMap INTEGER DEFAULT 0, isPartitionedAttributeSet INTEGER DEFAULT 0,
                    updateTime INTEGER DEFAULT 0
                )"""
            )
            conn.execute("PRAGMA user_version = 17")
            conn.execute(
                "INSERT INTO moz_cookies(originAttributes,name,value,host,path,expiry,lastAccessed,creationTime,isSecure,isHttpOnly) VALUES (?,?,?,?,?,?,?,?,?,?)",
                ("^userContextId=1", "old_c1", "stale1", ".github.com", "/", exp_ms, now_us, now_us, 1, 1),
            )
            conn.execute(
                "INSERT INTO moz_cookies(originAttributes,name,value,host,path,expiry,lastAccessed,creationTime,isSecure,isHttpOnly) VALUES (?,?,?,?,?,?,?,?,?,?)",
                ("^userContextId=3", "untouched_c3", "keep3", ".github.com", "/", exp_ms, now_us, now_us, 1, 1),
            )
            conn.commit()
            conn.close()
            zp = mod.ZenProfileInfo(name="mc", path=zp_dir, cookies_db_path=cdb, containers_path=zp_dir / "containers.json", sessions_path=zp_dir / "sessionstore.jsonlz4", is_default=True, schema_version=17)
            st = mod.ProfileImportStats(arc_profile="bundle", arc_display_name="bundle", user_context_id=0, container_name="Default")
            ck1 = mod.ConvertedCookie(
                origin_attributes="^userContextId=1", name="sess", value="v_c1", host=".github.com", base_domain="github.com", path="/",
                expiry_sec=exp_ms // 1000, expiry_ms=exp_ms, last_accessed_us=now_us, creation_time_us=now_us,
                update_time_us=now_us, is_secure=1, is_httponly=1, same_site_modern=mod.GECKO_SAMESITE_UNSET,
                same_site_legacy=1, raw_same_site=0, scheme_map=2, is_partitioned=0, source_profile="bundle",
            )
            ck2 = mod.dataclasses.replace(ck1, origin_attributes="^userContextId=2", value="v_c2")
            mod.apply_cookies_to_zen(zp, [([ck1, ck2], st)], conflict_policy="overwrite", dry_run=False)
            c_chk = sqlite3.connect(str(cdb))
            rows_mc = c_chk.execute("SELECT originAttributes, name, value FROM moz_cookies ORDER BY originAttributes, name").fetchall()
            c_chk.close()
            self.assertEqual(
                rows_mc,
                [("^userContextId=1", "sess", "v_c1"), ("^userContextId=2", "sess", "v_c2"), ("^userContextId=3", "untouched_c3", "keep3")],
            )

        # 2. BS13-02 & BS13-20a: _json_dumps_utf8_safe lone surrogates & bundle key/tag bijection
        sur_payload = {"lz": "abc\ud800def\udfff", "nested": ["\ud83d"]}
        dumped_sur = mod._json_dumps_utf8_safe(sur_payload)
        self.assertIn("\\ud800", dumped_sur)
        dumped_sur.encode("utf-8")
        tricky_bundle = {
            "format": "browser-sessions-bundle",
            "profiles": [],
            "__sp_lit__:foo": "bar",
            "__sp_k__:raw": 123,
            "k_sur\ud800": {"\$t"[1:]: "custom_tag", "v": "val\udfff"},
            "tag_collision": {"$t": "u8sp", "v": "not_base64"},
        }
        b_raw = mod.serialize_session_bundle_bytes(tricky_bundle)
        self.assertEqual(mod.deserialize_session_bundle_bytes(b_raw), tricky_bundle)

        # 3. BS13-05: Co-located non-Firebase IndexedDB preservation in apply_firebase_idb_to_chromium
        with tempfile.TemporaryDirectory() as td:
            c_prof_dir = Path(td) / "Default"
            c_prof_dir.mkdir()
            orig_u = "https://app.example.com"
            stem = mod._origin_url_to_chromium_idb_dir_stem(orig_u)
            ldb_d = c_prof_dir / "IndexedDB" / f"{stem}.indexeddb.leveldb"
            blb_d = c_prof_dir / "IndexedDB" / f"{stem}.indexeddb.blob" / "1"
            ldb_d.mkdir(parents=True)
            blb_d.mkdir(parents=True)
            (blb_d / "1").write_bytes(b"KEEP_OFFLINE_BLOB")
            oi = f"{stem}@1"
            other_data_k = mod._encode_idb_key_prefix_bytes(1, 1, 1) + b"\x01" + mod._encode_idb_utf16be_with_len("doc_1")
            other_kvs = [
                (b"\x00\x00\x00\x00\x00", b"\x05"),
                (b"\x00\x00\x00\x00\x01", b"\x01"),
                (b"\x00\x00\x00\x00\xc9" + mod._encode_idb_utf16be_with_len(oi) + mod._encode_idb_utf16be_with_len("appOfflineDb"), b"\x01"),
                (b"\x00\x01\x00\x00\x01", "appOfflineDb".encode("utf-16-be")),
                (other_data_k, b"\x01OFFLINE_DOC_PAYLOAD"),
            ]
            lg_b, l_seq = mod.build_leveldb_write_batches(other_kvs, start_seq=1)
            (ldb_d / "MANIFEST-000001").write_bytes(mod.build_leveldb_manifest_bytes("idb_cmp1", log_num=3, next_file_num=4, last_seq=l_seq))
            (ldb_d / "000003.log").write_bytes(lg_b)
            (ldb_d / "CURRENT").write_text("MANIFEST-000001\n", encoding="utf-8")

            c_info = mod.ArcProfileInfo(dir_name="Default", display_name="Default", account_email="", profile_dir=c_prof_dir, cookies_db_path=c_prof_dir / "Cookies")
            st_fb = mod.ProfileImportStats(arc_profile="src", arc_display_name="src", user_context_id=0, container_name="Default")
            fb_key = "firebase:authUser:AIzaTest:[DEFAULT]"
            fb_recs = {fb_key: {"fbase_key": fb_key, "value": {"uid": "u_42", "stsTokenManager": {"accessToken": "tok_42"}}}}
            mod.apply_firebase_idb_to_chromium(c_info, [([(orig_u, fb_recs, int(time.time() * 1_000_000) + 5_000_000, None)], st_fb)], conflict_policy="overwrite", now_us=int(time.time() * 1_000_000))

            live_after = mod._dump_idb_leveldb_live_records(ldb_d)
            self.assertEqual(live_after.get(other_data_k), b"\x01OFFLINE_DOC_PAYLOAD")
            self.assertEqual((blb_d / "1").read_bytes(), b"KEEP_OFFLINE_BLOB")
            fb_read, _ = mod.read_arc_profile_firebase_auth(c_prof_dir, use_cache=False)
            self.assertEqual(fb_read[orig_u][fb_key]["value"]["uid"], "u_42")


        # 4. BS13-06, BS13-13, BS13-15, BS13-16, BS13-18, BS13-19b, BS13-20b
        self.assertEqual(mod.strip_brackets_and_dots(".[::1]."), "::1")
        self.assertEqual(mod.html_escape_attr("a'b\"c<d>"), "a&#x27;b&quot;c&lt;d&gt;")
        self.assertFalse(mod._is_valid_chromium_ext_id("../../etc/passwd"))
        self.assertFalse(mod._is_valid_chromium_ext_id("zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"))
        self.assertTrue(mod._is_valid_chromium_ext_id("jinjaccalgkegednnccohejagnlnfdag"))
        self.assertFalse(mod._is_safe_gecko_addon_id("../evil@addon"))
        self.assertTrue(mod._is_safe_gecko_addon_id("uBlock0@raymondhill.net"))
        self.assertFalse(mod._download_verified_amo_xpi({"url": "https://evil.example/a.xpi", "hash": "sha256:" + "a" * 64}, Path("/tmp/nope.xpi")))
        self.assertFalse(mod._download_verified_amo_xpi({"url": "https://addons.mozilla.org/a.xpi", "hash": ""}, Path("/tmp/nope.xpi")))

        # SpiderMonkey SC & Blink V8 ArrayBuffer round-trip
        sc_blob = mod.encode_spidermonkey_structured_clone({"raw": b"\x00\x01\xfe\xff", "arr": [bytearray(b"xyz")]})
        sc_dec = mod.decode_spidermonkey_structured_clone(sc_blob)
        self.assertEqual(mod.base64.b64decode(sc_dec["raw"]), b"\x00\x01\xfe\xff")
        self.assertEqual(mod.base64.b64decode(sc_dec["arr"][0]), b"xyz")
        v8_blob = mod.encode_blink_v8_firebase_value({"fbase_key": "k", "value": {"bin": b"\x10\x20\x30"}})
        v8_dec = mod.decode_blink_v8_serialized_value(v8_blob, strip_record_version=True)
        self.assertEqual(v8_dec["value"]["bin"], [0x10, 0x20, 0x30])

        # Decompression bomb guard & LevelDB CURRENT confinement
        forged_lz4 = b"mozLz40\x00" + (1024).to_bytes(4, "little") + b"\x1f" + (b"\xff" * 80) + b"\x50abcde"
        with self.assertRaises(ValueError):
            mod.decompress_mozlz4(forged_lz4)
        with tempfile.TemporaryDirectory() as td:
            bad_ldb = Path(td) / "ldb"
            bad_ldb.mkdir()
            (bad_ldb / "CURRENT").write_text("../../etc/passwd\n", encoding="utf-8")
            self.assertIsNone(mod._resolve_leveldb_active_files(bad_ldb))

        # BS13-07, BS13-09, BS13-10, BS13-18b: cache2 host boundary, container perms, sessionstore back-history, proxy prefs
        with tempfile.TemporaryDirectory() as td:
            gp = Path(td) / "gecko_p"
            entries_d = gp / "cache2" / "entries"
            entries_d.mkdir(parents=True)
            def _mk_cache(fn: str, url_meta: str) -> Path:
                fp = entries_d / fn
                meta = b"\x00" * 32 + url_meta.encode("ascii") + b"\x00"
                fp.write_bytes(b"BODY" + meta + (4).to_bytes(4, "big"))
                return fp
            f_x = _mk_cache("1" * 40, ":https://x.com/home")
            f_subx = _mk_cache("2" * 40, ":https://api.x.com/v1")
            f_nf = _mk_cache("3" * 40, ":https://netflix.com/browse")
            alt_p = gp / "AlternateServices.txt"
            alt_p.write_text("0\tapi.x.com\t443\nhost\tnetflix.com\t443\n", encoding="utf-8")
            mod.purge_gecko_http_cache2(gp, target_base_domains={"x.com"}, dry_run=False)
            self.assertFalse(f_x.exists())
            self.assertFalse(f_subx.exists())
            self.assertTrue(f_nf.exists())
            self.assertNotIn("api.x.com", alt_p.read_text("utf-8"))
            self.assertIn("netflix.com", alt_p.read_text("utf-8"))
            mod.purge_gecko_http_cache2(gp, target_base_domains=None, dry_run=False)
            self.assertEqual(alt_p.read_text("utf-8"), "")

            (gp / "storage" / "default" / "https+++discord.com").mkdir(parents=True, exist_ok=True)
            (gp / "storage" / "default" / "https+++discord.com^userContextId=2").mkdir(parents=True, exist_ok=True)
            p_sq = gp / "permissions.sqlite"
            cp = sqlite3.connect(str(p_sq))
            cp.execute("CREATE TABLE moz_perms (id INTEGER PRIMARY KEY, origin TEXT, type TEXT, permission INTEGER, expireType INTEGER, expireTime INTEGER, modificationTime INTEGER)")
            cp.execute("INSERT INTO moz_perms(origin,type,permission,expireType,expireTime,modificationTime) VALUES ('https://discord.com^userContextId=2','persistent-storage',2,0,0,100)")
            cp.commit()
            cp.close()
            mod.ensure_gecko_discord_persistent_permissions(gp, dry_run=False)
            cp2 = sqlite3.connect(str(p_sq))
            p_rows = dict(cp2.execute("SELECT origin, permission FROM moz_perms WHERE type='persistent-storage'").fetchall())
            cp2.close()
            self.assertEqual(p_rows.get("https://discord.com"), 1)
            self.assertEqual(p_rows.get("https://discord.com^userContextId=2"), 1)

            ss_obj = {"windows": [{"tabs": [{"entries": [{"url": "https://docs.python.org/3/", "title": "Py"}, {"url": "https://github.com/settings", "title": "GH"}], "index": 2, "storage": {"https://github.com": {"a": "1"}}}]}]}
            (gp / "sessionstore.jsonlz4").write_bytes(mod.compress_mozlz4_literals(json.dumps(ss_obj).encode("utf-8")))
            mod.sanitize_gecko_sessionstore_for_domains(gp, target_base_domains={"github.com"}, dry_run=False)
            out_ss = json.loads(mod.decompress_mozlz4((gp / "sessionstore.jsonlz4").read_bytes()).decode("utf-8"))
            t_ent = out_ss["windows"][0]["tabs"][0]["entries"]
            self.assertEqual([e["url"] for e in t_ent], ["https://docs.python.org/3/", "https://github.com/settings"])
            self.assertEqual(t_ent[1]["triggeringPrincipal_base64"], "eyIzIjp7fX0=")

            prefs_f = gp / "prefs.js"
            prefs_f.write_text(
                'user_pref("network.http.max-persistent-connections-per-proxy", 256);\n'
                'user_pref("network.http.max-urgent-start-excessive-connections-per-host", 12);\n'
                'user_pref("network.http.http2.websockets", false);\n'
                'user_pref("network.proxy.default_pac_script_socks_version", 5);\n'
                'user_pref("network.proxy.socks5_remote_dns", "not_true");\n'
                'user_pref("network.proxy.socks_remote_dns", true);\n'
                'user_pref("browser.tabs.unloadOnLowMemory", false);\n',
                encoding="utf-8",
            )
            self.assertTrue(mod.ensure_gecko_proxy_websocket_prefs(gp, dry_run=False))
            self.assertFalse(mod.ensure_gecko_proxy_websocket_prefs(gp, dry_run=False))

        # BS13-03 & BS13-19b: /api/open_target ignores client launch_hint & UA detection
        self.assertEqual(mod._detect_http_request_browser_id(None, {"User-Agent": "Mozilla/5.0 Chrome/135.0 Ego/1.2"}, {"chrome", "ego"}), "ego")
        self.assertEqual(mod._detect_http_request_browser_id(None, {"Sec-CH-UA": '"Google Chrome Canary";v="137"'}, {"chrome", "chrome-canary"}), "chrome-canary")

        # BS13-20c: JSC verification of #masterCheck.indeterminate & #extMasterCheck.indeterminate
        jsc_bin = Path("/System/Library/Frameworks/JavaScriptCore.framework/Versions/Current/Helpers/jsc")
        if jsc_bin.is_file():
            html_doc = mod.GUI_TEMPLATE.replace("__CSRF_TOKEN__", json.dumps("tok-v0213")).replace("__TOOL_VERSION__", mod.TOOL_VERSION)
            main_js = mod.re.findall(r"<script\b[^>]*>(.*?)</script>", html_doc, flags=mod.re.S | mod.re.I)[-1]
            all_ids = sorted(set(mod.re.findall(r'id="([^"]+)"', html_doc)))
            harness_21 = f"""
const __ALL_IDS__ = {json.dumps(all_ids)};
const __MAIN_JS__ = {json.dumps(main_js)};
function makeEl(id) {{
  return {{
    id: id, value: "", textContent: "", innerHTML: "", checked: false, indeterminate: false, disabled: false,
    dataset: {{}}, style: {{}}, listeners: {{}},
    classList: {{ add: function(){{}}, remove: function(){{}}, toggle: function(){{}}, contains: function(){{ return false; }} }},
    addEventListener: function(ev, fn) {{ (this.listeners[ev] = this.listeners[ev] || []).push(fn); }},
    querySelectorAll: function() {{ return []; }}, querySelector: function() {{ return null; }},
    appendChild: function(c) {{ return c; }}, setAttribute: function() {{}}, focus: function() {{}}, click: function() {{}}
  }};
}}
const byId = {{}};
__ALL_IDS__.forEach(function(id) {{ byId[id] = makeEl(id); }});
byId["conflictPolicy"].value = "overwrite";
byId["hideTrackers"].checked = true;
const document = {{
  getElementById: function(id) {{ return byId[id] || (byId[id] = makeEl(id)); }},
  querySelectorAll: function() {{ return []; }}, querySelector: function() {{ return makeEl("q"); }},
  createElement: function(t) {{ return makeEl(t); }}, addEventListener: function() {{}},
  body: makeEl("body"), documentElement: makeEl("html")
}};
function makeStorage() {{ const m = {{}}; return {{ getItem: function(k){{ return m[k] || null; }}, setItem: function(k,v){{ m[k]=String(v); }}, removeItem: function(k){{ delete m[k]; }} }}; }}
function fetch(u) {{
  if (u === "/api/overview") return Promise.resolve({{ ok: true, status: 200, text: function(){{ return Promise.resolve(JSON.stringify({{ installed_browsers:[{{id:"arc",name:"Arc",engine:"chromium"}},{{id:"zen",name:"Zen",engine:"gecko"}}], source_browser_id:"arc", target_browser_id:"zen", source_profiles:[{{dir_name:"Default",display_name:"Default",spaces:[],cookie_file_exists:true,ls_exists:true}}], zen_profiles:[{{name:"def",path:"/tmp/z",is_default:true,schema_version:17}}], selected_zen_profile:"/tmp/z", target_running:false, mappings:[] }})); }} }});
  if (u.indexOf("/api/sites") === 0) return Promise.resolve({{ ok: true, status: 200, text: function(){{ return Promise.resolve(JSON.stringify({{ sites:[{{base_domain:"a.com",persistent_count:1,session_cookies:0,ls_origins:[],ls_key_count:0,has_auth_signal:true,is_tracker_domain:false,hosts:["a.com"],cookie_names:["s"],auth_cookie_names:["s"],ls_auth_keys:[],source_profiles:["Default"],sso_linked_domains:[],zen_existing_count:0,zen_ls_key_count:0,latest_activity_iso:"",is_dbsc_risk:false}},{{base_domain:"b.com",persistent_count:1,session_cookies:0,ls_origins:[],ls_key_count:0,has_auth_signal:true,is_tracker_domain:false,hosts:["b.com"],cookie_names:["s"],auth_cookie_names:["s"],ls_auth_keys:[],source_profiles:["Default"],sso_linked_domains:[],zen_existing_count:0,zen_ls_key_count:0,latest_activity_iso:"",is_dbsc_risk:false}}] }})); }} }});
  if (u.indexOf("/api/extensions") === 0) return Promise.resolve({{ ok: true, status: 200, text: function(){{ return Promise.resolve(JSON.stringify({{ extensions:[{{ext_key:"e1",name:"E1",version:"1",source_engine:"chromium",source_id:"jinjaccalgkegednnccohejagnlnfdag",target_engine:"gecko",target_id:"e1@a",can_migrate:true,enabled:true,has_config:true,storage_local_count:1,storage_sync_count:0,idb_item_count:0,target_installed:false,source_profiles:["Default"]}},{{ext_key:"e2",name:"E2",version:"1",source_engine:"chromium",source_id:"eimadpbcbfnmbkopoojfekhnkhdbieeh",target_engine:"gecko",target_id:"e2@a",can_migrate:true,enabled:true,has_config:true,storage_local_count:1,storage_sync_count:0,idb_item_count:0,target_installed:false,source_profiles:["Default"]}}] }})); }} }});
  return Promise.resolve({{ ok: true, status: 200, text: function(){{ return Promise.resolve("{{}}"); }} }});
}}
const fn = new Function("window","document","localStorage","sessionStorage","navigator","fetch","setTimeout","clearTimeout","URL","Blob","FileReader","TextDecoder", __MAIN_JS__ + "\\nreturn {{ setPartial: function(){{ allSites = [{{base_domain:'a.com',persistent_count:1,session_cookies:0,ls_origins:[],ls_key_count:0,has_auth_signal:true,is_tracker_domain:false,hosts:['a.com'],cookie_names:['s'],auth_cookie_names:['s'],ls_auth_keys:[],source_profiles:['Default'],sso_linked_domains:[],zen_existing_count:0,zen_ls_key_count:0,latest_activity_iso:'',is_dbsc_risk:false}},{{base_domain:'b.com',persistent_count:1,session_cookies:0,ls_origins:[],ls_key_count:0,has_auth_signal:true,is_tracker_domain:false,hosts:['b.com'],cookie_names:['s'],auth_cookie_names:['s'],ls_auth_keys:[],source_profiles:['Default'],sso_linked_domains:[],zen_existing_count:0,zen_ls_key_count:0,latest_activity_iso:'',is_dbsc_risk:false}}]; allExtensions = [{{ext_key:'e1',name:'E1',version:'1',source_engine:'chromium',source_id:'jinjaccalgkegednnccohejagnlnfdag',target_engine:'gecko',target_id:'e1@a',can_migrate:true,enabled:true,has_config:true,storage_local_count:1,storage_sync_count:0,idb_item_count:0,target_installed:false,source_profiles:['Default']}},{{ext_key:'e2',name:'E2',version:'1',source_engine:'chromium',source_id:'eimadpbcbfnmbkopoojfekhnkhdbieeh',target_engine:'gecko',target_id:'e2@a',can_migrate:true,enabled:true,has_config:true,storage_local_count:1,storage_sync_count:0,idb_item_count:0,target_installed:false,source_profiles:['Default']}}]; selectedDomains = new Set(['a.com']); renderSitesTable(); selectedExtIds = new Set(['e1']); renderExtensionsTable(); }} }};");
const hk = fn({{ innerWidth:1440, innerHeight:900, location:{{search:"",pathname:"/",hash:""}}, history:{{replaceState:function(){{}}}} }}, document, makeStorage(), makeStorage(), {{}}, fetch, function(){{return 1;}}, function(){{}}, {{}}, function(){{}}, function(){{}}, function(){{}});
(async function(){{
  for (let i = 0; i < 80; i++) await Promise.resolve();
  hk.setPartial();
  if (!byId["masterCheck"].indeterminate || byId["masterCheck"].checked) throw new Error("masterCheck indeterminate failed");
  if (!byId["extMasterCheck"].indeterminate || byId["extMasterCheck"].checked) throw new Error("extMasterCheck indeterminate failed");
  print("JSC_V0213_INDETERMINATE_OK");
}})().catch(function(e){{ print("ERR: " + e); throw e; }});
"""
            jr = subprocess.run([str(jsc_bin), "-e", harness_21], capture_output=True, text=True, timeout=15)
            self.assertEqual(jr.returncode, 0, f"JSC v0.2.13 failed: {jr.stdout}\n{jr.stderr}")
            self.assertIn("JSC_V0213_INDETERMINATE_OK", jr.stdout)



    def test_22_v0213_wave5_mutation_lock_idb_hex_blob_v8_recursion_bundle_cookies_and_invert_sso(self) -> None:
        # 1. W5-T1-01 & W5-T1-02: Source non-Firebase IDB isolation & hex-only blob cleanup (0xa vs 0x10="10")
        with tempfile.TemporaryDirectory() as td:
            src_p = Path(td) / "SrcDefault"
            dst_p = Path(td) / "DstDefault"
            src_p.mkdir()
            dst_p.mkdir()
            orig_u = "https://console.firebase.example"
            stem = mod._origin_url_to_chromium_idb_dir_stem(orig_u)
            oi = f"{stem}@1"

            # Source has BOTH firebaseLocalStorageDb (id=1) AND unrelated sourceOnlyCacheDb (id=2)
            s_ldb = src_p / "IndexedDB" / f"{stem}.indexeddb.leveldb"
            s_ldb.mkdir(parents=True)
            s_other_k = mod._encode_idb_key_prefix_bytes(2, 1, 1) + b"\x01" + mod._encode_idb_utf16be_with_len("leak_doc")
            fb_k = "firebase:authUser:AIzaW5:[DEFAULT]"
            fb_obj = {"fbase_key": fb_k, "value": {"uid": "u_w5", "stsTokenManager": {"accessToken": "tok_w5"}}}
            s_kvs = [
                (b"\x00\x00\x00\x00\x00", b"\x05"),
                (b"\x00\x00\x00\x00\x01", b"\x02"),
                (b"\x00\x00\x00\x00\xc9" + mod._encode_idb_utf16be_with_len(oi) + mod._encode_idb_utf16be_with_len("firebaseLocalStorageDb"), b"\x01"),
                (b"\x00\x00\x00\x00\xc9" + mod._encode_idb_utf16be_with_len(oi) + mod._encode_idb_utf16be_with_len("sourceOnlyCacheDb"), b"\x02"),
                (mod._encode_idb_key_prefix_bytes(1, 1, 1) + b"\x01" + mod._encode_idb_utf16be_with_len(fb_k), mod.encode_blink_v8_firebase_value(fb_obj, record_version=1)),
                (s_other_k, b"\x01SHOULD_NOT_COPY_TO_DST"),
            ]
            slg, sseq = mod.build_leveldb_write_batches(s_kvs, start_seq=1)
            (s_ldb / "MANIFEST-000001").write_bytes(mod.build_leveldb_manifest_bytes("idb_cmp1", log_num=3, next_file_num=4, last_seq=sseq))
            (s_ldb / "000003.log").write_bytes(slg)
            (s_ldb / "CURRENT").write_text("MANIFEST-000001\n", encoding="utf-8")

            # Empty dst: sourceOnlyCacheDb must NOT leak via blind copytree!
            c_dst = mod.ArcProfileInfo(dir_name="Default", display_name="Default", account_email="", profile_dir=dst_p, cookies_db_path=dst_p / "Cookies")
            st_w5 = mod.ProfileImportStats(arc_profile="src", arc_display_name="src", user_context_id=0, container_name="Default")
            now_u = int(time.time() * 1_000_000)
            mod.apply_firebase_idb_to_chromium(c_dst, [([(orig_u, {fb_k: fb_obj}, now_u, src_p)], st_w5)], conflict_policy="overwrite", now_us=now_u)
            d_ldb = dst_p / "IndexedDB" / f"{stem}.indexeddb.leveldb"
            d_live1 = mod._dump_idb_leveldb_live_records(d_ldb)
            self.assertNotIn(s_other_k, d_live1)

            # Now populate dst with old firebaseLocalStorageDb at db_id=10 (hex "a") and non-Firebase DB at db_id=16 (hex "10")!
            shutil.rmtree(d_ldb)
            d_ldb.mkdir(parents=True)
            blb_a = dst_p / "IndexedDB" / f"{stem}.indexeddb.blob" / "a"
            blb_10_hex = dst_p / "IndexedDB" / f"{stem}.indexeddb.blob" / "10"
            blb_a.mkdir(parents=True)
            blb_10_hex.mkdir(parents=True)
            (blb_a / "1").write_bytes(b"OLD_FB_BLOB")
            (blb_10_hex / "1").write_bytes(b"KEEP_DB16_HEX10_BLOB")
            db16_k = mod._encode_idb_key_prefix_bytes(16, 1, 1) + b"\x01" + mod._encode_idb_utf16be_with_len("keep16")
            d_kvs = [
                (b"\x00\x00\x00\x00\x00", b"\x05"),
                (b"\x00\x00\x00\x00\x01", b"\x10"),
                (b"\x00\x00\x00\x00\xc9" + mod._encode_idb_utf16be_with_len(oi) + mod._encode_idb_utf16be_with_len("firebaseLocalStorageDb"), (10).to_bytes(1, "little")),
                (b"\x00\x00\x00\x00\xc9" + mod._encode_idb_utf16be_with_len(oi) + mod._encode_idb_utf16be_with_len("importantAppDb16"), (16).to_bytes(1, "little")),
                (db16_k, b"\x01DB16_SURVIVES"),
            ]
            dlg, dseq = mod.build_leveldb_write_batches(d_kvs, start_seq=1)
            (d_ldb / "MANIFEST-000001").write_bytes(mod.build_leveldb_manifest_bytes("idb_cmp1", log_num=3, next_file_num=4, last_seq=dseq))
            (d_ldb / "000003.log").write_bytes(dlg)
            (d_ldb / "CURRENT").write_text("MANIFEST-000001\n", encoding="utf-8")

            mod.apply_firebase_idb_to_chromium(c_dst, [([(orig_u, {fb_k: fb_obj}, now_u + 1000, None)], st_w5)], conflict_policy="overwrite", now_us=now_u + 1000)
            self.assertFalse(blb_a.exists())
            self.assertEqual((blb_10_hex / "1").read_bytes(), b"KEEP_DB16_HEX10_BLOB")
            d_live2 = mod._dump_idb_leveldb_live_records(d_ldb)
            self.assertEqual(d_live2.get(db16_k), b"\x01DB16_SURVIVES")

        # 2. W5-T1-07, W5-T1-08, W5-T1-10: Cycle/depth guards, record_version=255 (0xff 0x01), V8 StringObject, & libcrypto encrypt/decrypt
        cyc: list = []
        cyc.append(cyc)
        with self.assertRaises(ValueError):
            mod.encode_spidermonkey_structured_clone(cyc)
        with self.assertRaises(ValueError):
            mod.encode_blink_v8_firebase_value(cyc)
        v8_255 = mod.encode_blink_v8_firebase_value({"fbase_key": "k", "value": {"ok": 255}}, record_version=255)
        self.assertEqual(v8_255[0], 0xFF)
        self.assertEqual(mod.decode_blink_v8_serialized_value(v8_255, strip_record_version=True)["value"]["ok"], 255)
        v8_strobj = bytes.fromhex("ff15fe000000000000000000000000ff0f") + b's"\x05hello'
        self.assertEqual(mod.decode_blink_v8_serialized_value(v8_strobj, strip_record_version=False), "hello")
        k16, iv16 = b"0123456789abcdef", b"                "
        ct_enc = mod._openssl_cbc_encrypt(k16, iv16, b"secret_cookie_payload")
        self.assertIsNotNone(ct_enc)
        self.assertEqual(mod._openssl_cbc_decrypt(k16, iv16, ct_enc), b"secret_cookie_payload")

        # 3. W5-T2-01, W5-T2-02, W5-T2-04, W5-T2-06: Bundle partitioned=skip, invalid cookie rejection, CLI missing bundle exit=2, ext substring filter
        exp_f = int((time.time() + 7200) * 1000)
        b_sample = {
            "format": "browser-sessions-bundle",
            "version": 2,
            "source_engine": "chromium",
            "profiles": [{
                "profile_id": "Default",
                "display_name": "Default",
                "cookies": [
                    {"host": ".example.com", "name": "part_ck", "value": "p1", "path": "/", "expiry_ms": exp_f, "is_secure": 1, "is_httponly": 1, "top_site": "https://news.example"},
                    {"host": ".example.com", "name": "__Secure-bad", "value": "b1", "path": "/", "expiry_ms": exp_f, "is_secure": 0, "is_httponly": 1, "top_site": ""},
                    {"host": ".example.com", "name": "good_ck", "value": "g1", "path": "/", "expiry_ms": exp_f, "is_secure": 1, "is_httponly": 1, "top_site": ""},
                ],
                "local_storage": {},
                "firebase_idb": {},
            }],
            "extensions": [{"ext_key": "e1", "name": "Violentmonkey Userscripts", "source_profiles": ["Default"]}],
        }
        filt_b = mod.filter_bundle_dict_for_export(b_sample, include_extensions=True, selected_extension_ids=["violentmonkey"])
        self.assertEqual(len(filt_b.get("extensions") or []), 1)
        with tempfile.TemporaryDirectory() as td:
            zp_d = Path(td) / "zen_b"
            zp_d.mkdir()
            (zp_d / "prefs.js").write_text("", encoding="utf-8")
            (Path(td) / "profiles.ini").write_text("[Profile0]\nName=default\nIsRelative=1\nPath=zen_b\nDefault=1\n", encoding="utf-8")
            rep_b = mod.run_universal_session_migration(
                source_selector=None, target_selector=str(Path(td)), bundle_data=b_sample,
                partitioned_mode="skip", conflict_policy="skip", dry_run=False, quit_target=False, relaunch_target=False,
            )
            self.assertEqual(rep_b.summary_totals()["skipped_partitioned"], 1)
            self.assertEqual(rep_b.summary_totals()["skipped_invalid"], 1)
            self.assertEqual(rep_b.verified_target_total, 1)
        cli_miss = subprocess.run(["/usr/bin/python3", "browser_sessions.py", "--from-bundle", "/nonexistent/nope_bundle_12345.json", "sites"], capture_output=True, text=True, timeout=10)
        self.assertEqual(cli_miss.returncode, 2)
        self.assertIn("bundle_read_failed", cli_miss.stderr)

        # 4. W5-T3-01 & W5-T3-04: HTTP Transfer-Encoding 400, missing Host 403, and concurrent /api/rollback 409 busy
        import http.client
        srv, tok = mod.create_gui_http_server(port=0)
        srv_port = srv.server_address[1]
        t_srv = mod.threading.Thread(target=srv.serve_forever, daemon=True)
        t_srv.start()
        try:
            c1 = http.client.HTTPConnection("127.0.0.1", srv_port, timeout=5)
            c1.putrequest("GET", "/api/health", skip_host=True)
            c1.endheaders()
            r_nohost = c1.getresponse()
            r_nohost.read()
            self.assertEqual(r_nohost.status, 403)
            c1.close()

            c2 = http.client.HTTPConnection("127.0.0.1", srv_port, timeout=5)
            c2.request("POST", "/api/scan", body=b"", headers={"Host": f"127.0.0.1:{srv_port}", "X-C2F-Token": tok, "Transfer-Encoding": "chunked"})
            r_te = c2.getresponse()
            r_te.read()
            self.assertEqual(r_te.status, 400)
            c2.close()
        finally:
            srv.shutdown()
            srv.server_close()

        # 5. W5-T3-05: JSC verification that #btnInvertVis excludes hidden tracker SSO peers
        jsc_bin = Path("/System/Library/Frameworks/JavaScriptCore.framework/Versions/Current/Helpers/jsc")
        if jsc_bin.is_file():
            html_doc = mod.GUI_TEMPLATE.replace("__CSRF_TOKEN__", json.dumps("tok-w5")).replace("__TOOL_VERSION__", mod.TOOL_VERSION)
            main_js = mod.re.findall(r"<script\b[^>]*>(.*?)</script>", html_doc, flags=mod.re.S | mod.re.I)[-1]
            all_ids = sorted(set(mod.re.findall(r'id="([^"]+)"', html_doc)))
            h_w5 = f"""
const __ALL_IDS__ = {json.dumps(all_ids)};
const __MAIN_JS__ = {json.dumps(main_js)};
function makeEl(id) {{
  return {{
    id: id, value: "", textContent: "", innerHTML: "", checked: false, indeterminate: false, disabled: false,
    dataset: {{}}, style: {{}}, listeners: {{}},
    classList: {{ add: function(){{}}, remove: function(){{}}, toggle: function(){{}}, contains: function(){{ return false; }} }},
    addEventListener: function(ev, fn) {{ (this.listeners[ev] = this.listeners[ev] || []).push(fn); }},
    click: function() {{ (this.listeners["click"] || []).forEach(function(fn){{ fn({{ preventDefault:function(){{}}, stopPropagation:function(){{}} }}); }}); }},
    querySelectorAll: function() {{ return []; }}, querySelector: function() {{ return null; }},
    appendChild: function(c) {{ return c; }}, setAttribute: function() {{}}, focus: function() {{}}
  }};
}}
const byId = {{}};
__ALL_IDS__.forEach(function(id) {{ byId[id] = makeEl(id); }});
byId["hideTrackers"].checked = true; byId["autoLinkSso"].checked = true;
const document = {{
  getElementById: function(id) {{ return byId[id] || (byId[id] = makeEl(id)); }},
  querySelectorAll: function() {{ return []; }}, querySelector: function() {{ return makeEl("q"); }},
  createElement: function(t) {{ return makeEl(t); }}, addEventListener: function() {{}},
  body: makeEl("body"), documentElement: makeEl("html")
}};
function makeStorage() {{ const m={{}}; return {{ getItem:function(k){{return m[k]||null;}}, setItem:function(k,v){{m[k]=String(v);}}, removeItem:function(k){{delete m[k];}} }}; }}
function fetch() {{ return Promise.resolve({{ ok:true, status:200, text:function(){{ return Promise.resolve("{{}}"); }} }}); }}
const fn = new Function("window","document","localStorage","sessionStorage","navigator","fetch","setTimeout","clearTimeout","URL","Blob","FileReader","TextDecoder", __MAIN_JS__ + "\\nreturn {{ runTest: function(){{ allSites = [{{base_domain:'github.com',persistent_count:1,session_count:0,ls_origins:[],ls_key_count:0,has_auth_signal:true,is_tracker_domain:false,hosts:['github.com'],cookie_names:['s'],auth_cookie_names:['s'],ls_auth_keys:[],source_profiles:['Default'],sso_linked_domains:['doubleclick.net','githubassets.com'],zen_existing_count:0,zen_ls_key_count:0,latest_activity_iso:'',is_dbsc_risk:false}},{{base_domain:'githubassets.com',persistent_count:1,session_count:0,ls_origins:[],ls_key_count:0,has_auth_signal:false,is_tracker_domain:false,hosts:['githubassets.com'],cookie_names:['a'],auth_cookie_names:[],ls_auth_keys:[],source_profiles:['Default'],sso_linked_domains:['github.com'],zen_existing_count:0,zen_ls_key_count:0,latest_activity_iso:'',is_dbsc_risk:false}},{{base_domain:'doubleclick.net',persistent_count:1,session_count:0,ls_origins:[],ls_key_count:0,has_auth_signal:false,is_tracker_domain:true,hosts:['doubleclick.net'],cookie_names:['t'],auth_cookie_names:[],ls_auth_keys:[],source_profiles:['Default'],sso_linked_domains:['github.com'],zen_existing_count:0,zen_ls_key_count:0,latest_activity_iso:'',is_dbsc_risk:false}}]; selectedDomains = new Set(); renderSitesTable(); byId['btnInvertVis'].click(); return Array.from(selectedDomains).sort(); }} }};");
const hk = fn({{ innerWidth:1440, innerHeight:900, location:{{search:"",pathname:"/",hash:""}}, history:{{replaceState:function(){{}}}} }}, document, makeStorage(), makeStorage(), {{}}, fetch, function(){{return 1;}}, function(){{}}, {{}}, function(){{}}, function(){{}}, function(){{}});
(async function(){{ for (let i = 0; i < 80; i++) await Promise.resolve(); const got = hk.runTest(); if (JSON.stringify(got) !== JSON.stringify(["github.com","githubassets.com"])) throw new Error("btnInvertVis leaked tracker: " + JSON.stringify(got)); print("JSC_W5_INVERT_SSO_OK"); }})().catch(function(e){{ print("ERR: " + e); throw e; }});
"""
            jr = subprocess.run([str(jsc_bin), "-e", h_w5], capture_output=True, text=True, timeout=15)
            self.assertEqual(jr.returncode, 0, f"JSC W5 failed: {jr.stdout}\n{jr.stderr}")
            self.assertIn("JSC_W5_INVERT_SSO_OK", jr.stdout)



    def test_23_v0214_cjk_idb_key_multiprofile_merge_ipv6_idb_http_fuzz_and_singleton_lock(self) -> None:
        # 1. BS14-01: Gecko IDB key trailing-zero EOF padding (U+4E00 '一', U+AC00 '가', U+007F)
        for sample_k in ("测试一", "한국어가", "key_\x7f", "一", "가", "normal_ascii"):
            enc_k = mod.encode_gecko_idb_key(sample_k)
            self.assertEqual(mod.decode_gecko_idb_key(enc_k), sample_k)

        # 2. BS14-03: IPv6 Firebase IDB stem round-trip & malformed port guard
        self.assertIsNone(mod._origin_url_to_chromium_idb_dir_stem("http://example.com:99999"))
        if mod.os.name != "nt":
            self.assertEqual(mod._origin_url_to_chromium_idb_dir_stem("http://[::1]:8080"), "http_[::1]_8080")
            with tempfile.TemporaryDirectory() as td:
                cp_ipv6 = Path(td) / "Default"
                cp_ipv6.mkdir()
                c_inf = mod.ArcProfileInfo(dir_name="Default", display_name="Default", account_email="", profile_dir=cp_ipv6, cookies_db_path=cp_ipv6 / "Cookies")
                st6 = mod.ProfileImportStats(arc_profile="s", arc_display_name="s", user_context_id=0, container_name="Default")
                fk6 = "firebase:authUser:AIzaIPv6:[DEFAULT]"
                mod.apply_firebase_idb_to_chromium(
                    c_inf, [([("http://[::1]:8080", {fk6: {"fbase_key": fk6, "value": {"uid": "ipv6_u"}}}, 1000, None)], st6)],
                    conflict_policy="overwrite", now_us=2000,
                )
                rd6, _ = mod.read_arc_profile_firebase_auth(cp_ipv6, use_cache=False)
                self.assertEqual(rd6["http://[::1]:8080"][fk6]["value"]["uid"], "ipv6_u")

        # 3. BS14-05: Multi-profile -> single-target LocalStorage & Firebase IDB merge (Chromium & Gecko)
        with tempfile.TemporaryDirectory() as td:
            c_tgt_d = Path(td) / "ChrTarget"
            c_tgt_d.mkdir()
            c_tgt = mod.ArcProfileInfo(dir_name="Default", display_name="Default", account_email="", profile_dir=c_tgt_d, cookies_db_path=c_tgt_d / "Cookies")
            st_a = mod.ProfileImportStats(arc_profile="Default", arc_display_name="Default", user_context_id=0, container_name="Default")
            st_b = mod.ProfileImportStats(arc_profile="Profile 1", arc_display_name="Profile 1", user_context_id=0, container_name="Default")
            mod.apply_local_storage_to_chromium(
                c_tgt,
                [
                    ([("https://github.com", {"shared": "newer_p1", "only_p1": "1"}, 2_000_000)], st_a),
                    ([("https://github.com", {"shared": "older_p2", "only_p2": "2"}, 1_000_000)], st_b),
                ],
                conflict_policy="newer",
                now_us=3_000_000,
            )
            ls_chr_out, _ = mod.read_arc_profile_local_storage(c_tgt_d, use_cache=False)
            self.assertEqual(ls_chr_out["https://github.com"], {"shared": "newer_p1", "only_p1": "1", "only_p2": "2"})

            fk_a = "firebase:authUser:AppA:[DEFAULT]"
            fk_b = "firebase:authUser:AppB:[DEFAULT]"
            mod.apply_firebase_idb_to_chromium(
                c_tgt,
                [
                    ([("https://app.example.com", {fk_a: {"fbase_key": fk_a, "value": {"uid": "ua"}}}, 1_000_000, None)], st_a),
                    ([("https://app.example.com", {fk_b: {"fbase_key": fk_b, "value": {"uid": "ub"}}}, 2_000_000, None)], st_b),
                ],
                conflict_policy="newer",
                now_us=5_000_000,
            )
            fb_chr_out, _ = mod.read_arc_profile_firebase_auth(c_tgt_d, use_cache=False)
            self.assertEqual(fb_chr_out["https://app.example.com"][fk_a]["value"]["uid"], "ua")
            self.assertEqual(fb_chr_out["https://app.example.com"][fk_b]["value"]["uid"], "ub")

        # 4. BS14-08: SingletonLock hostname & non-Chromium PID rejection + --user-data-dir isolation
        chrome_spec = mod.CHROMIUM_SPECS_BY_ID["chrome"]
        self.assertIsNone(mod._is_singleton_lock_pid_valid(f"other-remote-host.example-{mod.os.getpid()}", chrome_spec))
        if mod.os.name != "nt":
            # Current test runner PID is Python, NOT Chrome, so recycled PID must be rejected!
            import socket as _sk
            self.assertIsNone(mod._is_singleton_lock_pid_valid(f"{_sk.gethostname()}-{mod.os.getpid()}", chrome_spec))
        with tempfile.TemporaryDirectory() as td:
            ud_a = (Path(td) / "ud_a").resolve()
            ud_b = (Path(td) / "ud_b").resolve()
            ud_a.mkdir()
            ud_b.mkdir()
            self.assertTrue(mod._cmdline_has_conflicting_user_data_dir(f'/Applications/Google Chrome.app/Contents/MacOS/Google Chrome --user-data-dir="{ud_b}"', ud_a))
            self.assertFalse(mod._cmdline_has_conflicting_user_data_dir(f'/Applications/Google Chrome.app/Contents/MacOS/Google Chrome --user-data-dir="{ud_a}"', ud_a))

        # 5. BS14-07: HTTP API fuzzing (deeply nested JSON 400, non-list domain filter 400, non-string export passphrase 400, bad bundle 400, bad policy 400)
        import http.client
        srv, tok = mod.create_gui_http_server(port=0)
        sp = srv.server_address[1]
        t_s = mod.threading.Thread(target=srv.serve_forever, daemon=True)
        t_s.start()
        try:
            def _raw_post(path_s: str, raw_body: bytes) -> Tuple[int, dict]:
                conn_h = http.client.HTTPConnection("127.0.0.1", sp, timeout=5)
                conn_h.request("POST", path_s, body=raw_body, headers={"Host": f"127.0.0.1:{sp}", "X-C2F-Token": tok, "Content-Type": "application/json"})
                resp_h = conn_h.getresponse()
                data_h = json.loads(resp_h.read().decode("utf-8"))
                st_code = resp_h.status
                conn_h.close()
                return st_code, data_h

            st_deep, d_deep = _raw_post("/api/scan", ("[" * 1500 + "]" * 1500).encode("utf-8"))
            self.assertEqual(st_deep, 400)
            self.assertEqual(d_deep.get("code"), "bad_json")

            st_str, d_str = _raw_post("/api/export", json.dumps({"selected_base_domains": "github.com"}).encode("utf-8"))
            self.assertEqual(st_str, 400)
            self.assertEqual(d_str.get("code"), "invalid_args")

            st_pw, d_pw = _raw_post("/api/export", json.dumps({"passphrase": 12345, "bundle_data": {"format": "browser-sessions-bundle", "profiles": []}}).encode("utf-8"))
            self.assertEqual(st_pw, 400)
            self.assertEqual(d_pw.get("code"), "invalid_args")

            st_bdl, d_bdl = _raw_post("/api/scan", json.dumps({"bundle_data": {"format": "browser-sessions-bundle", "profiles": "bad"}}).encode("utf-8"))
            self.assertEqual(st_bdl, 400)
            self.assertEqual(d_bdl.get("code"), "bundle_invalid")

            st_pol, d_pol = _raw_post("/api/import", json.dumps({"conflict_policy": "invalid_mode", "dry_run": True}).encode("utf-8"))
            self.assertEqual(st_pol, 400)
            self.assertEqual(d_pol.get("code"), "invalid_args")
        finally:
            srv.shutdown()
            srv.server_close()

    def test_24_v0215_wave7_gecko_lock_isolation_bundle_containers_chromium_scan_and_ext_backfill(self) -> None:
        import http.client
        import os
        import unittest.mock

        # 1. Gecko lock PID/host/comm validation & multi-profile isolation
        ff_spec = mod.GECKO_SPECS_BY_ID["firefox"]
        self.assertIsNone(mod._parse_gecko_lock_symlink_pid("127.0.0.1:+-1", ff_spec))
        self.assertIsNone(mod._parse_gecko_lock_symlink_pid("127.0.0.1:+0", ff_spec))
        self.assertIsNone(mod._parse_gecko_lock_symlink_pid("127.0.0.1:+1", ff_spec))
        self.assertIsNone(mod._parse_gecko_lock_symlink_pid(f"remote-nfs-host.example:+{os.getpid()}", ff_spec))
        if os.name != "nt":
            self.assertIsNone(mod._parse_gecko_lock_symlink_pid(f"127.0.0.1:+{os.getpid()}", ff_spec, verify_comm=True))

        with tempfile.TemporaryDirectory() as td:
            g_root = Path(td) / "ff_root"
            pa = (g_root / "Profiles" / "prof_a").resolve()
            pb = (g_root / "Profiles" / "prof_b").resolve()
            outside = (Path(td) / "outside_prof").resolve()
            pa.mkdir(parents=True)
            pb.mkdir(parents=True)
            outside.mkdir(parents=True)
            (pa / "prefs.js").write_text("", encoding="utf-8")
            (pb / "prefs.js").write_text("", encoding="utf-8")
            (outside / "prefs.js").write_text("", encoding="utf-8")
            (g_root / "profiles.ini").write_text(
                f"[Profile0]\nName=Escaped\nIsRelative=1\nPath=../../outside_prof\n\n"
                f"[Profile1]\nName=AbsInRel\nIsRelative=1\nPath={outside}\n\n"
                f"[Profile2]\nName=SafeA\nIsRelative=1\nPath=Profiles/prof_a\nDefault=1\n",
                encoding="utf-8",
            )
            parsed_g = mod._parse_zen_root(g_root)
            self.assertEqual([p.name for p in parsed_g], ["SafeA"])

            self.assertTrue(mod._gecko_cmdline_has_conflicting_profile(f'/Applications/Firefox.app/Contents/MacOS/firefox -profile "{pa}"', pb))
            self.assertFalse(mod._gecko_cmdline_has_conflicting_profile(f'/Applications/Firefox.app/Contents/MacOS/firefox -profile "{pb}"', pb))
            os.symlink(f"127.0.0.1:+{os.getpid()}", str(pa / "lock"))
            with unittest.mock.patch.object(mod, "_find_gecko_main_pids", return_value=[os.getpid()]):
                self.assertEqual(mod._find_gecko_pids_for_profile(ff_spec, pb), [])
                self.assertEqual(mod._find_gecko_pids_for_profile(ff_spec, pa), [os.getpid()])

        # 2. Discord host-boundary check & container wrap-around
        self.assertTrue(mod._is_discord_gecko_origin_dir_name("https+++discord.com^userContextId=2"))
        self.assertTrue(mod._is_discord_gecko_origin_dir_name("https+++discord.com+8443"))
        self.assertFalse(mod._is_discord_gecko_origin_dir_name("https+++discord.com.evil.com"))

        zp_wrap = mod.ZenProfileInfo(
            name="wrap", path=self.zen_prof_dir, is_default=True,
            cookies_db_path=self.zen_prof_dir / "cookies.sqlite",
            containers_path=self.zen_prof_dir / "containers.json",
            sessions_path=self.zen_prof_dir / "zen-sessions.jsonlz4",
            schema_version=16, containers=[], all_reserved_context_ids={1},
            last_user_context_id=0x7FFFFFFE, workspaces=[],
        )
        ap_stub = mod.ArcProfileInfo("Profile 1", "Work", "", self.arc_root, self.arc_root / "Cookies", [])
        mapped_w = mod.build_profile_mappings([ap_stub], zp_wrap)
        self.assertEqual(mapped_w[0].user_context_id, 2)

        # 3. Bundle multi-container catalog scan + extension extra_sources backfill + manifest & Stylus guards
        bdl_mc = {
            "format": "browser-sessions-bundle",
            "version": 1,
            "source": {"engine": "gecko", "browser_id": "zen", "browser_name": "Zen"},
            "profiles": [{
                "id": "p1", "label": "P1", "cookies": [],
                "local_storage": {"https://app.example.com": {"shared_k": "1"}},
                "local_storage_by_container": {"2": {"https://app.example.com": {"shared_k": "1"}, "https://chat.only-container.example": {"accessToken": "jwt_secret"}}},
                "firebase_idb": {},
                "firebase_idb_by_container": {"3": {"https://fb.only-container.example": {"firebase:authUser:key:[DEFAULT]": {"uid": "u1"}}}},
            }],
        }
        cat_mc = {e.base_domain: e for e in mod.scan_any_site_catalog(None, bundle_data=bdl_mc)}
        self.assertEqual(cat_mc["example.com"].ls_key_count, 1)
        self.assertTrue(cat_mc["only-container.example"].has_auth_signal)
        self.assertIn("firebase:authUser", cat_mc["only-container.example"].idb_auth_keys)

        self.assertFalse(mod._is_safe_gecko_addon_id('bad"quote@ext'))
        self.assertFalse(mod._is_safe_gecko_addon_id("bad'quote@ext"))
        self.assertFalse(mod._is_safe_gecko_addon_id("bad;semi@ext"))
        mf_out = mod._transcode_chromium_manifest_for_gecko(
            {"manifest_version": 3, "name": "T", "version": "1.0", "content_security_policy": "script-src 'self'", "commands": {"_execute_browser_action": {"suggested_key": {"default": "Alt+S"}}}},
            "t@example.org",
        )
        self.assertEqual(mf_out["content_security_policy"], {"extension_pages": "script-src 'self'"})
        self.assertIn("_execute_action", mf_out["commands"])

        s_loc_sty = {"style-1": {"id": 1, "name": "Existing"}}
        self.assertEqual(mod._bridge_stylus_styles_into_storage_local(s_loc_sty, [{"id": 1, "name": "Dup"}, {"id": 2, "name": "New"}]), 1)
        self.assertEqual(s_loc_sty["style-1"]["name"], "Existing")
        self.assertEqual(s_loc_sty["style-2"]["name"], "New")

        merged_ext = mod._merge_ext_profile_item(
            {"source_engine": "bundle", "source_id": "ext1", "storage_local_count": 2, "bundle_payload": {"storage_local": {"a": 1, "shared": "win"}}},
            {"source_engine": "bundle", "source_id": "ext1", "storage_local_count": 1, "bundle_payload": {"storage_local": {"b": 2, "shared": "lose"}}},
            "Profile 2",
        )
        cfg_bf = {"storage_local": {"a": 1, "shared": "win"}, "storage_sync": {}, "stylus_styles": []}
        mod._merge_extra_sources_into_cfg(cfg_bf, merged_ext)
        self.assertEqual(cfg_bf["storage_local"], {"a": 1, "b": 2, "shared": "win"})

        # 4. /api/scan Gecko->Chromium stale zen_profile fallback & /api/decode_bundle type validation
        with tempfile.TemporaryDirectory() as td2:
            chr_ud = Path(td2) / "chr_ud"
            (chr_ud / "Default" / "Network").mkdir(parents=True)
            (chr_ud / "Profile 1" / "Network").mkdir(parents=True)
            for p_sub in ("Default", "Profile 1"):
                cdb = sqlite3.connect(str(chr_ud / p_sub / "Network" / "Cookies"))
                mod._ensure_chromium_cookies_initialized(cdb)
                cdb.commit()
                cdb.close()
            (chr_ud / "Local State").write_text(json.dumps({"profile": {"last_used": "Profile 1"}}), encoding="utf-8")
            srv2, tok2 = mod.create_gui_http_server(arc_path=str(self.arc_root), zen_path=str(chr_ud), port=0)
            sp2 = srv2.server_address[1]
            t2 = threading.Thread(target=srv2.serve_forever, daemon=True)
            t2.start()
            try:
                def _post2(p_u: str, obj: dict) -> Tuple[int, dict]:
                    c_h = http.client.HTTPConnection("127.0.0.1", sp2, timeout=5)
                    c_h.request("POST", p_u, body=json.dumps(obj).encode("utf-8"), headers={"Host": f"127.0.0.1:{sp2}", "X-C2F-Token": tok2, "Content-Type": "application/json"})
                    r_h = c_h.getresponse()
                    d_h = json.loads(r_h.read().decode("utf-8"))
                    st_c = r_h.status
                    c_h.close()
                    return st_c, d_h

                st_sc, d_sc = _post2("/api/scan", {"zen_profile": "/nonexistent/zen/Profiles/old.default"})
                self.assertEqual(st_sc, 200)
                self.assertTrue(d_sc["selected_zen_path"].endswith("Profile 1"))

                st_db1, d_db1 = _post2("/api/decode_bundle", {"raw_b64": 12345})
                self.assertEqual(st_db1, 400)
                self.assertEqual(d_db1.get("code"), "invalid_args")

                st_db2, d_db2 = _post2("/api/decode_bundle", {"raw_b64": "e30=", "passphrase": ["bad"]})
                self.assertEqual(st_db2, 400)
                self.assertEqual(d_db2.get("code"), "invalid_args")
            finally:
                srv2.shutdown()
                srv2.server_close()

        # 5. Bundle -> Gecko container_map remapping & exclude_domain_filters vs auto_link_sso WAF guard
        with tempfile.TemporaryDirectory() as td3:
            z_dir = Path(td3) / "zen_tgt"
            z_dir.mkdir(parents=True)
            (z_dir / "prefs.js").write_text("", encoding="utf-8")
            zc_ex = sqlite3.connect(str(z_dir / "cookies.sqlite"))
            mod._ensure_moz_cookies_initialized(zc_ex)
            fut_ms = int((time.time() + 86400) * 1000)
            now_u = int(time.time() * 1_000_000)
            zc_ex.execute(
                "INSERT INTO moz_cookies (originAttributes, name, value, host, path, expiry, lastAccessed, creationTime, isSecure, isHttpOnly, sameSite, schemeMap, isPartitionedAttributeSet, updateTime) VALUES ('', 'cf_clearance', 'keep_openai_waf', '.openai.com', '/', ?, ?, ?, 1, 1, 256, 2, 0, ?)",
                (fut_ms, now_u, now_u + 1, now_u),
            )
            zc_ex.commit()
            zc_ex.close()

            bdl_cm = {
                "format": "browser-sessions-bundle",
                "version": 1,
                "source": {"engine": "gecko", "browser_id": "firefox", "browser_name": "Firefox"},
                "profiles": [{
                    "id": "work_prof", "label": "Work",
                    "cookies": [{
                        "host": ".chatgpt.com", "name": "__Secure-next-auth.session-token", "value": "tok_ok",
                        "path": "/", "expiry_ms": fut_ms, "is_secure": 1, "is_httponly": 1,
                        "same_site": 1, "scheme_map": 2, "user_context_id": 2,
                    }],
                    "local_storage": {},
                    "local_storage_by_container": {"2": {"https://chatgpt.com": {"oai-did": "did_2"}}},
                    "firebase_idb": {},
                }],
            }
            mod.run_universal_session_migration(
                source_selector=None,
                target_selector=str(z_dir),
                bundle_data=bdl_cm,
                domain_filters=["chatgpt.com"],
                exclude_domain_filters=["openai.com"],
                container_map={"2": 7},
                auto_link_sso=True,
                strip_waf_cookies=True,
                dry_run=False,
            )
            zc_chk = sqlite3.connect(str(z_dir / "cookies.sqlite"))
            rows_chk = {(r[0], r[1], r[2]): r[3] for r in zc_chk.execute("SELECT originAttributes, host, name, value FROM moz_cookies").fetchall()}
            zc_chk.close()
            self.assertEqual(rows_chk.get(("^userContextId=7", ".chatgpt.com", "__Secure-next-auth.session-token")), "tok_ok")
            self.assertEqual(rows_chk.get(("", ".openai.com", "cf_clearance")), "keep_openai_waf")
            self.assertTrue((z_dir / "storage" / "default" / "https+++chatgpt.com^userContextId=7" / "ls" / "data.sqlite").is_file())

    def test_25_v0216_wave8_binary_codecs_bundle_filters_cookie_parity_dynamic_backup_and_gui(self) -> None:
        import math
        import re
        import subprocess
        import zipfile

        # 1. Snappy uncompressed cap, trailing-garbage guard & Snappy Framing 64 KiB / budget guard
        with self.assertRaises(ValueError):
            mod.snappy_decompress(b"\x80\x02", max_uncompressed_bytes=64)
        with self.assertRaises(ValueError):
            mod.snappy_decompress(b"\x00trailing")
        self.assertEqual(mod.snappy_decompress(b"\x00"), b"")

        big_uncomp = mod.snappy_compress(b"A" * 128)
        crc_big = struct.pack("<I", mod.leveldb_masked_crc32c(b"A" * 128))
        clen_b = len(crc_big + big_uncomp).to_bytes(3, "little")
        framed_128 = b"\xff\x06\x00\x00sNaPpY\x00" + clen_b + crc_big + big_uncomp
        self.assertEqual(mod.decompress_snappy_framed(framed_128, max_output_bytes=128), b"A" * 128)
        with self.assertRaises(ValueError):
            mod.decompress_snappy_framed(framed_128, max_output_bytes=64)

        # 2. LevelDB log CRC-32C validation (non-zero bad CRC skipped; zero-CRC synthetic kept; unknown rtype resets fragment)
        good_payload = b"ok_rec"
        good_crc = mod.leveldb_masked_crc32c(bytes([1]) + good_payload)
        bad_rec = struct.pack("<IHB", 0xDEADBEEF, len(good_payload), 1) + good_payload
        zero_rec = struct.pack("<IHB", 0, 4, 1) + b"zero"
        good_rec = struct.pack("<IHB", good_crc, len(good_payload), 1) + good_payload
        frag_first = struct.pack("<IHB", 0, 3, 2) + b"AAA"
        frag_bad_type = struct.pack("<IHB", 0, 2, 99) + b"XX"
        frag_last = struct.pack("<IHB", 0, 3, 4) + b"BBB"
        recs_out = mod._iter_leveldb_log_records(bad_rec + zero_rec + good_rec + frag_first + frag_bad_type + frag_last)
        self.assertEqual(recs_out, [b"zero", b"ok_rec"])

        # 3. LevelDB MANIFEST atomic VersionEdit staging on truncated second record
        ldb_trunc = self.root / "ldb_manifest_trunc"
        ldb_trunc.mkdir(parents=True)
        ve1 = bytes([7, 0, 5, 1, 10])  # add file #5 level 0
        ve2_trunc = bytes([7, 0, 6])  # truncated varint metadata
        man_bytes = struct.pack("<IHB", 0, len(ve1), 1) + ve1 + struct.pack("<IHB", 0, len(ve2_trunc), 1) + ve2_trunc
        (ldb_trunc / "MANIFEST-000001").write_bytes(man_bytes)
        (ldb_trunc / "CURRENT").write_text("MANIFEST-000001\n", encoding="utf-8")
        self.assertIsNone(mod._resolve_leveldb_active_files(ldb_trunc))

        # 4. V8 odd UTF-16 byte count, dense-array OOM bound & external blob symlink confinement + SpiderMonkey -0.0
        with self.assertRaises(ValueError):
            mod.decode_blink_v8_serialized_value(b"\xff\x15c\x03abc", strip_record_version=False)
        with self.assertRaises(ValueError):
            mod.decode_blink_v8_serialized_value(b"\xff\x15A\x80\x80\x04$", strip_record_version=False)

        sm_neg_zero = mod.decode_spidermonkey_structured_clone(mod.encode_spidermonkey_structured_clone(-0.0))
        self.assertIsInstance(sm_neg_zero, float)
        self.assertEqual(math.copysign(1.0, sm_neg_zero), -1.0)

        # 5. Gecko LSNG odd-length UTF-16 row isolation & Gecko Firebase external .files/<fid> + symlink block
        g_prof = self.root / "gecko_w8"
        ls_dir = g_prof / "storage" / "default" / "https+++app.example.com" / "ls"
        ls_dir.mkdir(parents=True)
        ls_conn = sqlite3.connect(str(ls_dir / "data.sqlite"))
        ls_conn.execute("CREATE TABLE data (key TEXT PRIMARY KEY, utf16_length INTEGER, conversion_type INTEGER, compression_type INTEGER, last_access_time INTEGER, value BLOB)")
        ls_conn.execute("INSERT INTO data VALUES ('bad_utf16', 1, 0, 0, 1, ?)", (b"\x41\x00\x42",))
        ls_conn.execute("INSERT INTO data VALUES ('good_key', 2, 1, 0, 1, ?)", (b"ok_val",))
        ls_conn.commit()
        ls_conn.close()
        ls_map, _ = mod.read_gecko_profile_local_storage(g_prof, use_cache=False)
        self.assertEqual(ls_map.get(0, {}).get("https://app.example.com"), {"good_key": "ok_val"})

        idb_dir = g_prof / "storage" / "default" / "https+++app.example.com" / "idb"
        idb_dir.mkdir(parents=True)
        fb_sq = idb_dir / mod.gecko_idb_sqlite_filename("firebaseLocalStorageDb")
        fb_files = fb_sq.with_suffix(".files")
        fb_files.mkdir(parents=True)
        fb_sc = mod.encode_spidermonkey_structured_clone({"fbase_key": "firebase:authUser:KEY:[DEFAULT]", "value": {"uid": "u_ext_1"}})
        fb_comp = mod.snappy_compress(fb_sc)
        fb_crc = struct.pack("<I", mod.leveldb_masked_crc32c(fb_sc))
        fb_framed = b"\xff\x06\x00\x00sNaPpY\x00" + len(fb_crc + fb_comp).to_bytes(3, "little") + fb_crc + fb_comp
        (fb_files / "1").write_bytes(fb_framed)
        outside_secret = self.root / "outside_fb.bin"
        outside_secret.write_bytes(fb_framed.replace(b"u_ext_1", b"u_BAD_9"))
        (fb_files / "2").symlink_to(outside_secret)
        fb_conn = sqlite3.connect(str(fb_sq))
        fb_conn.execute("CREATE TABLE object_data (object_store_id INTEGER, key BLOB, index_data_values BLOB, file_ids TEXT, data BLOB)")
        fb_conn.execute("INSERT INTO object_data VALUES (1, ?, NULL, '1', NULL)", (mod.encode_gecko_idb_key("firebase:authUser:KEY:[DEFAULT]"),))
        fb_conn.execute("INSERT INTO object_data VALUES (1, ?, NULL, '2', NULL)", (mod.encode_gecko_idb_key("firebase:authUser:KEY2:[DEFAULT]"),))
        fb_conn.commit()
        fb_conn.close()
        fb_res, _ = mod.read_gecko_profile_firebase_auth(g_prof)
        self.assertEqual(list(fb_res.get(0, {}).get("https://app.example.com", {}).keys()), ["firebase:authUser:KEY:[DEFAULT]"])

        # 6. Bundle lone-surrogate + literal prefix key round-trip, malformed escape rejection & filter_bundle_dict_for_export
        tricky_bdl = {
            "format": "browser-sessions-bundle",
            "version": 1,
            "profiles": [{
                "profile_name": "Default",
                "cookies": [
                    {"host": "sub.example.com", "base_domain": "example.com", "name": "c_sub", "value": "1", "path": "app", "expiry_ms": int((time.time() + 3600) * 1000), "is_secure": 1, "is_httponly": 1, "same_site": 1, "scheme_map": 0, "creation_us": -500},
                    {"host": "other.example.com", "base_domain": "example.com", "name": "c_other", "value": "2", "path": "/", "expiry_ms": int((time.time() + 3600) * 1000), "is_secure": 1, "is_httponly": 1, "same_site": 1, "scheme_map": 2},
                    {"host": ".chatgpt.com", "base_domain": "chatgpt.com", "name": "__Secure-next-auth.session-token", "value": "t1", "path": "/", "expiry_ms": int((time.time() + 3600) * 1000), "is_secure": 1, "is_httponly": 1, "same_site": 1, "scheme_map": 2},
                    {"host": ".openai.com", "base_domain": "openai.com", "name": "__Secure-next-auth.session-token", "value": "t2", "path": "/", "expiry_ms": int((time.time() + 3600) * 1000), "is_secure": 1, "is_httponly": 1, "same_site": 1, "scheme_map": 2},
                ],
                "local_storage": {
                    "https://sub.example.com": {
                        "__sp_k__:\ud800": "__sp_lit__:\udfff",
                        "__sp_lit__:plain": "ok",
                    }
                },
                "firebase_idb": {},
            }],
        }
        raw_json_b = mod.serialize_session_bundle_bytes(tricky_bdl, passphrase=None)
        rt_bdl = mod.deserialize_session_bundle_bytes(raw_json_b, passphrase=None)
        rt_ls = rt_bdl["profiles"][0]["local_storage"]["https://sub.example.com"]
        self.assertEqual(rt_ls["__sp_k__:\ud800"], "__sp_lit__:\udfff")
        self.assertEqual(rt_ls["__sp_lit__:plain"], "ok")

        with self.assertRaises(mod.MigrationError):
            mod.deserialize_session_bundle_bytes(b'{"format":"browser-sessions-bundle","version":1,"profiles":[{"__sp_k__:@@@":1}]}')
        with self.assertRaises(mod.MigrationError):
            mod.deserialize_session_bundle_bytes(b'{"format":"browser-sessions-bundle","version":1,"profiles":"not_a_list"}')

        flt_sub = mod.filter_bundle_dict_for_export(tricky_bdl, domain_filters=["sub.example.com"], auto_link_sso=False)
        self.assertEqual([c["name"] for c in flt_sub["profiles"][0]["cookies"]], ["c_sub"])
        flt_sso = mod.filter_bundle_dict_for_export(
            tricky_bdl,
            domain_filters=["chatgpt.com"],
            exclude_domain_filters=["openai.com"],
            auto_link_sso=True,
        )
        self.assertEqual([c["base_domain"] for c in flt_sso["profiles"][0]["cookies"]], ["chatgpt.com"])

        # 7. Cookie localhost SameSite=None (0) + schemeMap=0 parity & relative bundle cookie path migration
        lh_prof_dir = self.root / "gecko_lh"
        lh_prof_dir.mkdir(parents=True)
        lh_db = sqlite3.connect(str(lh_prof_dir / "cookies.sqlite"))
        lh_db.execute("CREATE TABLE moz_cookies (id INTEGER PRIMARY KEY, originAttributes TEXT, name TEXT, value TEXT, host TEXT, path TEXT, expiry INTEGER, lastAccessed INTEGER, creationTime INTEGER, isSecure INTEGER, isHttpOnly INTEGER, inBrowserElement INTEGER, sameSite INTEGER, rawSameSite INTEGER, schemeMap INTEGER)")
        now_s = int(time.time())
        lh_db.execute("INSERT INTO moz_cookies VALUES (1, '', 'dev_sid', 'v_lh', 'localhost', '/', ?, ?, ?, 0, 1, 0, 0, 0, 0)", ((now_s + 3600) * 1000, now_s * 1_000_000, now_s * 1_000_000))
        lh_db.commit()
        lh_db.close()
        lh_info = mod.ZenProfileInfo(
            name="lh",
            path=lh_prof_dir,
            is_default=True,
            cookies_db_path=lh_prof_dir / "cookies.sqlite",
            containers_path=lh_prof_dir / "containers.json",
            sessions_path=lh_prof_dir / "zen-sessions.jsonlz4",
            schema_version=16,
        )
        lh_cks, _ = mod.read_and_convert_gecko_profile_cookies(lh_info, now_us=now_s * 1_000_000)
        self.assertEqual(len(lh_cks), 1)
        self.assertEqual(lh_cks[0].same_site_modern, 0)
        self.assertEqual(lh_cks[0].scheme_map, 0)

        tgt_g_rel = self.root / "gecko_rel_tgt"
        tgt_g_rel.mkdir(parents=True)
        (tgt_g_rel / "prefs.js").write_text("// gecko\n", encoding="utf-8")
        c_init = sqlite3.connect(str(tgt_g_rel / "cookies.sqlite"))
        mod._ensure_moz_cookies_initialized(c_init)
        c_init.close()
        rep_rel = mod.run_universal_session_migration(
            source_selector=None,
            target_selector=str(tgt_g_rel),
            bundle_data=flt_sub,
            include_local_storage=False,
            dry_run=False,
        )
        self.assertEqual(rep_rel.summary_totals()["added"], 1)
        rel_conn = sqlite3.connect(str(tgt_g_rel / "cookies.sqlite"))
        rel_row = rel_conn.execute("SELECT path, schemeMap, creationTime FROM moz_cookies WHERE name='c_sub'").fetchone()
        rel_conn.close()
        self.assertEqual(rel_row[0], "/app")
        self.assertEqual(rel_row[1], 0)
        self.assertGreater(rel_row[2], 0)

        # 8. Dynamic Gecko pre-existing XPI + extension storage backup/rollback & Chromium dir SHA-256 + cleanup
        dyn_g = self.root / "gecko_dyn_bk"
        (dyn_g / "extensions").mkdir(parents=True)
        c_dyn_init = sqlite3.connect(str(dyn_g / "cookies.sqlite"))
        mod._ensure_moz_cookies_initialized(c_dyn_init)
        c_dyn_init.close()
        orig_xpi = dyn_g / "extensions" / "addon@example.org.xpi"
        orig_xpi.write_bytes(b"ORIG_XPI_V1")
        ext_st_dir = dyn_g / "storage" / "default" / "moz-extension+++11111111-2222-3333-4444-555555555555"
        ext_st_dir.mkdir(parents=True)
        (ext_st_dir / "state.bin").write_bytes(b"ORIG_STATE")
        dyn_info = mod.ZenProfileInfo(
            name="dyn",
            path=dyn_g,
            is_default=True,
            cookies_db_path=dyn_g / "cookies.sqlite",
            containers_path=dyn_g / "containers.json",
            sessions_path=dyn_g / "zen-sessions.jsonlz4",
            schema_version=16,
        )
        bk_dyn = mod.create_zen_backup(dyn_info, include_extensions=True, touched_xpi_names=())
        mod._ensure_dynamic_gecko_existing_backed_up(
            bk_dyn,
            dyn_g,
            rel_files=["extensions/addon@example.org.xpi"],
            ls_dir_names=["moz-extension+++11111111-2222-3333-4444-555555555555"],
        )
        orig_xpi.write_bytes(b"MUTATED_XPI_V2")
        (ext_st_dir / "state.bin").write_bytes(b"MUTATED_STATE")
        mod.rollback_zen_backup(dyn_info, backup_dir=bk_dyn, quit_zen=False, relaunch_zen=False)
        self.assertEqual(orig_xpi.read_bytes(), b"ORIG_XPI_V1")
        self.assertEqual((ext_st_dir / "state.bin").read_bytes(), b"ORIG_STATE")

        # 9. ZIP manifest cap & unpacked XPI symlink guard + Chromium Migrated Extensions empty cleanup
        zp_cap = self.root / "oversized_manifest.xpi"
        with zipfile.ZipFile(zp_cap, "w") as zf:
            zf.writestr("manifest.json", json.dumps({"name": "x" * 200}))
        with zipfile.ZipFile(zp_cap, "r") as zf:
            self.assertEqual(mod._read_zip_json_dict_capped(zf, "manifest.json", max_bytes=64), {})

        sym_ext_src = self.root / "sym_unpacked"
        sym_ext_src.mkdir(parents=True)
        real_mf = self.root / "outside_manifest.json"
        real_mf.write_text('{"manifest_version": 2, "name": "Sym", "version": "1.0"}', encoding="utf-8")
        (sym_ext_src / "manifest.json").symlink_to(real_mf)
        self.assertFalse(mod._package_unpacked_dir_as_xpi(sym_ext_src, "sym@example.org", self.root / "out_sym.xpi"))

        chr_bk_prof = self.root / "ChrBk" / "Default"
        (chr_bk_prof / "Network").mkdir(parents=True)
        self._create_arc_db(chr_bk_prof / "Network" / "Cookies", [])
        mig_unp = chr_bk_prof / "Migrated Extensions" / "ext_alpha"
        mig_unp.mkdir(parents=True)
        (mig_unp / "manifest.json").write_text('{"name":"Alpha","version":"1.0"}', encoding="utf-8")
        chr_info = mod.ArcProfileInfo(
            dir_name="Default",
            display_name="Default",
            account_email="",
            profile_dir=chr_bk_prof,
            cookies_db_path=chr_bk_prof / "Network" / "Cookies",
        )
        new_only = chr_bk_prof / "Migrated Extensions" / "ext_new"
        cbk = mod.create_chromium_backup(chr_info, external_descriptor_paths=[mig_unp, new_only])
        (mig_unp / "manifest.json").write_text('{"name":"Alpha","version":"2.0"}', encoding="utf-8")
        new_only.mkdir(parents=True)
        (new_only / "manifest.json").write_text("{}", encoding="utf-8")
        mod.rollback_chromium_backup(chr_bk_prof, backup_dir=cbk, quit_target=False, relaunch_target=False)
        self.assertIn('"1.0"', (mig_unp / "manifest.json").read_text(encoding="utf-8"))
        self.assertFalse(new_only.exists())

        # 10. HTTP API schema validation (/api/scan non-str browser, /api/export whitespace passphrase) & GUI JS check
        srv, tok = mod.create_gui_http_server(arc_path=str(chr_bk_prof.parent), zen_path=str(dyn_g), port=0)
        th_s = threading.Thread(target=srv.serve_forever, daemon=True)
        th_s.start()
        try:
            burl = f"http://127.0.0.1:{srv.server_address[1]}"
            wire_bdl = json.loads(raw_json_b.decode("utf-8"))
            for ep, payload in (
                ("/api/scan", {"source_browser": 123}),
                ("/api/scan", {"bundle_data": {"format": "browser-sessions-bundle", "version": 1, "profiles": [{"__sp_k__:@@@": 1}]}}),
                ("/api/export", {"bundle_mode": True, "bundle_data": wire_bdl, "passphrase": "   "}),
            ):
                rq = urllib.request.Request(
                    burl + ep,
                    data=json.dumps(payload).encode("utf-8"),
                    headers={"Content-Type": "application/json", "X-C2F-Token": tok},
                    method="POST",
                )
                with self.assertRaises(urllib.error.HTTPError) as ctx_e:
                    urllib.request.urlopen(rq, timeout=5)
                self.assertEqual(ctx_e.exception.code, 400)
        finally:
            srv.shutdown()
            srv.server_close()

        self.assertIn("swapSnap", mod.GUI_TEMPLATE)
        self.assertIn('st.status === "not_found"', mod.GUI_TEMPLATE)
        jsc_bin = "/System/Library/Frameworks/JavaScriptCore.framework/Versions/Current/Helpers/jsc"
        if Path(jsc_bin).is_file():
            sc_blocks = re.findall(r"<script>(.*?)</script>", mod.GUI_TEMPLATE, re.S)
            self.assertTrue(len(sc_blocks) >= 1)
            js_tmp = self.root / "gui_v0216_check.js"
            js_tmp.write_text(f"function _syntax_only() {{\n{sc_blocks[-1]}\n}}\n", encoding="utf-8")
            cp = subprocess.run([jsc_bin, str(js_tmp)], capture_output=True, text=True, timeout=10)
            self.assertEqual(cp.returncode, 0, cp.stderr or cp.stdout)

    def test_26_extension_page_prefs_secure_mac_encrypted_hash_and_profile_isolation(self) -> None:
        import base64

        pw = "unit-test-safe-storage-pw"
        dev_id = mod._get_chromium_pref_device_ids()[0]
        vm_beta = "opokoaglpekkimldnlggpoagmjegichg"
        lumno_id = "nggfkkbmogmadfoikakkfegkoilfcfao"
        unp_id = "bdblhecpihlhafnkhdbkdfgdpldihmbn"
        vm_gid = "{aecec67f-0d10-4fa7-b7c7-609a2db280cf}"

        # 1. Build source Chromium ("Tabbit") with split Preferences + Secure Preferences
        src_chr = self.root / "SrcTabbit"
        src_p0 = src_chr / "Default"
        self._create_arc_db(src_p0 / "Network" / "Cookies", [])

        for cid_x, nm_x, ver_x, perms_x in (
            (vm_beta, "Violentmonkey BETA", "2.50.8", ["storage", "userScripts", "<all_urls>"]),
            (lumno_id, "Lumno", "1.4.0", ["storage", "<all_urls>"]),
        ):
            vd = src_p0 / "Extensions" / cid_x / f"{ver_x}_0"
            (vd / "_metadata").mkdir(parents=True, exist_ok=True)
            (vd / "manifest.json").write_text(
                json.dumps({"manifest_version": 3, "name": nm_x, "version": ver_x, "permissions": perms_x}),
                encoding="utf-8",
            )
            (vd / "_metadata" / "verified_contents.json").write_text('[{"signed_content":{}}]', encoding="utf-8")

        unp_src = self.root / "ChatClubUnpacked"
        unp_src.mkdir(parents=True, exist_ok=True)
        (unp_src / "manifest.json").write_text(
            json.dumps({
                "manifest_version": 3,
                "name": "ChatClub Dev",
                "version": "2.0.0",
                "permissions": ["storage"],
                "optional_permissions": ["userScripts"],
            }),
            encoding="utf-8",
        )

        # Split keys across plain Preferences (newAllowFileAccess, commands, pinned) and Secure Preferences (user_scripts_enabled, incognito, withholding)
        (src_p0 / "Preferences").write_text(
            json.dumps({
                "extensions": {
                    "pinned_extensions": [vm_beta, unp_id],
                    "commands": {
                        "mac:Alt+Shift+V": {"command_name": "toggleInjection", "extension": vm_beta, "global": False},
                    },
                    "settings": {
                        vm_beta: {"newAllowFileAccess": True},
                    },
                }
            }),
            encoding="utf-8",
        )
        worlds_cfg = {"configuration": {"_default": {"csp": "script-src 'self' 'unsafe-eval'", "messaging": True}}}
        (src_p0 / "Secure Preferences").write_text(
            json.dumps({
                "extensions": {
                    "settings": {
                        vm_beta: {
                            "state": 1,
                            "location": 1,
                            "path": f"{vm_beta}/2.50.8_0",
                            "from_webstore": True,
                            "incognito": True,
                            "user_scripts_enabled": True,
                            "user_scripts_worlds": worlds_cfg,
                            "withholding_permissions": True,
                            "runtime_granted_permissions": {
                                "api": [],
                                "explicit_host": ["https://example.com/*"],
                                "manifest_permissions": [],
                                "scriptable_host": ["https://example.com/*"],
                            },
                        },
                        lumno_id: {
                            "state": 1,
                            "location": 1,
                            "path": f"{lumno_id}/1.4.0_0",
                            "from_webstore": True,
                        },
                        unp_id: {
                            "state": 1,
                            "location": 4,
                            "path": str(unp_src),
                            "from_webstore": False,
                            "newAllowFileAccess": True,
                            "runtime_granted_permissions": {
                                "api": ["userScripts"],
                                "explicit_host": [],
                                "manifest_permissions": [],
                                "scriptable_host": [],
                            },
                        },
                    }
                }
            }),
            encoding="utf-8",
        )
        mod._write_chromium_json_leveldb_dir(src_p0 / "Local Extension Settings" / vm_beta, {"scripts": [1]}, conflict_policy="overwrite")

        disc_src = {e["source_id"]: e for e in mod.discover_chromium_profile_extensions(src_p0, "Default")}
        self.assertTrue(disc_src[vm_beta]["allow_user_scripts"])
        self.assertTrue(disc_src[vm_beta]["allow_file_access"])
        self.assertTrue(disc_src[vm_beta]["allow_incognito"])
        self.assertTrue(disc_src[vm_beta]["withholding_permissions"])
        self.assertIn("mac:Alt+Shift+V", disc_src[vm_beta]["shortcut_commands"])
        self.assertTrue(disc_src[unp_id]["allow_user_scripts"])
        self.assertTrue(disc_src[unp_id]["allow_file_access"])

        # 2. Build multi-profile target Chromium ("ego lite": Profile 1 sibling + Profile 2 target) with MAC + EncryptedHashStore
        tgt_chr = self.root / "TgtEgoLite"
        tgt_p1 = tgt_chr / "Profile 1"
        tgt_p2 = tgt_chr / "Profile 2"
        self._create_arc_db(tgt_p1 / "Network" / "Cookies", [])
        self._create_arc_db(tgt_p2 / "Network" / "Cookies", [])
        (tgt_chr / "Local State").write_text(
            json.dumps({"profile": {"info_cache": {"Profile 1": {"name": "For Agents"}, "Profile 2": {"name": "Work"}}}}),
            encoding="utf-8",
        )

        # Helper to build cryptographically valid Secure Preferences (MAC + v10 EncryptedHashStore)
        v_tmp = mod.EphemeralArcKeyVault(tgt_chr, explicit_passphrase=pw)
        v_tmp.unlock()
        aes_key = bytearray(v_tmp._mac_cbc_key)
        v_tmp.forget()
        signer_seed = mod._ChromiumSecurePrefsSigner(
            can_write=True, uses_macs=True, uses_enc_hashes=True, device_id=dev_id, cbc_key=aes_key, enc_prefix=b"v10"
        )
        try:
            # Pre-existing legacy External Extensions/<vm_beta>.json caused location=6 in Profile 2 & unacked [8192] in Profile 1;
            # PLUS legacy External Extensions/<kagi_id>.json (no longer in source Tabbit!) acked at location=6 in BOTH Profile 1 & Profile 2
            kagi_id = "alblebhaoakdgapamjdifdfnaicpnklm"
            ext_json_dir = tgt_chr / "External Extensions"
            ext_json_dir.mkdir(parents=True, exist_ok=True)
            stale_vm_json = ext_json_dir / f"{vm_beta}.json"
            stale_vm_json.write_text('{"external_update_url":"https://clients2.google.com/service/update2/crx"}', encoding="utf-8")
            stale_kagi_json = ext_json_dir / f"{kagi_id}.json"
            stale_kagi_json.write_text('{"external_update_url":"https://clients2.google.com/service/update2/crx"}', encoding="utf-8")

            for pf_d in (tgt_p1, tgt_p2):
                v_d = pf_d / "Extensions" / vm_beta / "2.50.8_0"
                (v_d / "_metadata").mkdir(parents=True, exist_ok=True)
                (v_d / "manifest.json").write_text(
                    json.dumps({"manifest_version": 3, "name": "Violentmonkey BETA", "version": "2.50.8", "permissions": ["storage", "userScripts"]}),
                    encoding="utf-8",
                )
                (v_d / "_metadata" / "verified_contents.json").write_text('[{"signed_content":{}}]', encoding="utf-8")

                k_d = pf_d / "Extensions" / kagi_id / "0.1.12_0"
                (k_d / "_metadata").mkdir(parents=True, exist_ok=True)
                (k_d / "manifest.json").write_text(
                    json.dumps({"manifest_version": 3, "name": "Kagi Translate", "version": "0.1.12", "permissions": ["storage"]}),
                    encoding="utf-8",
                )
                (k_d / "_metadata" / "verified_contents.json").write_text('[{"signed_content":{}}]', encoding="utf-8")

            (tgt_p1 / "Preferences").write_text(json.dumps({"extensions": {"pinned_extensions": []}}), encoding="utf-8")
            (tgt_p2 / "Preferences").write_text(
                json.dumps({
                    "extensions": {
                        "external_uninstalls": [vm_beta],
                        "commands": {
                            "mac:Alt+Shift+V": {"command_name": "deadCmd", "extension": "deadbeefdeadbeefdeadbeefdeadbeef", "global": False}
                        },
                    }
                }),
                encoding="utf-8",
            )

            sp1_init: Dict[str, object] = {"extensions": {"settings": {}}, "protection": {"macs": {}}}
            signer_seed.sign_extension_setting(
                sp1_init,
                vm_beta,
                {"location": 6, "path": f"{vm_beta}/2.50.8_0", "disable_reasons": [8192], "from_webstore": True},
            )
            signer_seed.sign_extension_setting(
                sp1_init,
                kagi_id,
                {"location": 6, "path": f"{kagi_id}/0.1.12_0", "ack_external": True, "external_first_run": True, "from_webstore": True},
            )
            signer_seed.finalize(sp1_init)
            (tgt_p1 / "Secure Preferences").write_text(json.dumps(sp1_init), encoding="utf-8")

            sp2_init: Dict[str, object] = {
                "account_values": {"extensions": {"ui": {"developer_mode": False}}},
                "extensions": {"settings": {}, "ui": {"developer_mode": False}},
                "protection": {"macs": {"account_values": {"extensions": {"ui": {}}}}},
            }
            signer_seed.sign_developer_mode(sp2_init, False)
            signer_seed.sign_extension_setting(
                sp2_init,
                kagi_id,
                {"location": 6, "path": f"{kagi_id}/0.1.12_0", "ack_external": True, "external_first_run": True, "from_webstore": True},
            )
            signer_seed.sign_extension_setting(
                sp2_init,
                vm_beta,
                {
                    "location": 6,
                    "path": f"{vm_beta}/2.50.8_0",
                    "ack_external": True,
                    "from_webstore": True,
                    "withholding_permissions": False,
                    "granted_permissions": {"api": ["storage"], "explicit_host": ["<all_urls>"], "manifest_permissions": [], "scriptable_host": []},
                    "active_permissions": {"api": ["storage"], "explicit_host": ["<all_urls>"], "manifest_permissions": [], "scriptable_host": []},
                },
            )
            signer_seed.finalize(sp2_init)
            (tgt_p2 / "Secure Preferences").write_text(json.dumps(sp2_init), encoding="utf-8")
        finally:
            signer_seed.close()

        snap_p1_pref = (tgt_p1 / "Preferences").read_bytes()
        snap_p1_sec = (tgt_p1 / "Secure Preferences").read_bytes()
        snap_p2_pref = (tgt_p2 / "Preferences").read_bytes()
        snap_p2_sec = (tgt_p2 / "Secure Preferences").read_bytes()

        # 3. Execute migration SrcTabbit -> TgtEgoLite (Profile 2)
        rep26 = mod.run_universal_session_migration(
            source_selector=str(src_chr),
            target_selector=str(tgt_chr),
            target_profile_selector="Profile 2",
            selected_base_domains=[],
            include_cookies=False,
            include_local_storage=False,
            include_extensions=True,
            install_missing_extensions=True,
            conflict_policy="overwrite",
            target_explicit_passphrase=pw,
            dry_run=False,
        )
        self.assertEqual(rep26.summary_totals()["extensions_updated"], 1)
        self.assertEqual(rep26.summary_totals()["extensions_installed"], 2)
        self.assertIsNone(rep26.pending_extension_guide)

        # Verify Profile 2 Secure Preferences has valid MAC + EncryptedHashStore and full details-page settings
        sp2_after = json.loads((tgt_p2 / "Secure Preferences").read_text(encoding="utf-8"))
        v_chk2 = mod._ChromiumSecurePrefsSigner.from_target(sp2_after, tgt_chr, mod.infer_chromium_browser_spec(tgt_chr), explicit_passphrase=pw)
        try:
            self.assertTrue(v_chk2.can_write and v_chk2.uses_macs and v_chk2.uses_enc_hashes)
        finally:
            v_chk2.close()

        st2 = sp2_after["extensions"]["settings"]
        self.assertEqual(st2[vm_beta]["location"], 1)
        self.assertNotIn("ack_external", st2[vm_beta])
        self.assertIs(st2[vm_beta]["user_scripts_enabled"], True)
        self.assertEqual(st2[vm_beta]["user_scripts_worlds"], worlds_cfg)
        self.assertIs(st2[vm_beta]["incognito"], True)
        self.assertIs(st2[vm_beta]["newAllowFileAccess"], True)
        self.assertIs(st2[vm_beta]["withholding_permissions"], True)
        self.assertIn("userScripts", st2[vm_beta]["granted_permissions"]["api"])
        self.assertEqual(st2[vm_beta]["runtime_granted_permissions"]["explicit_host"], ["https://example.com/*"])

        # Lumno installed per-profile (location=1) without writing External Extensions/lumno.json
        self.assertEqual(st2[lumno_id]["location"], 1)
        self.assertTrue((tgt_p2 / "Extensions" / lumno_id / "1.4.0_0" / "manifest.json").is_file())
        self.assertFalse((tgt_chr / "External Extensions" / f"{lumno_id}.json").exists())

        # Unpacked extension registered at location=4 with developer_mode=True (+ account_values mirror) and userScripts runtime grant
        self.assertEqual(st2[unp_id]["location"], 4)
        self.assertIs(st2[unp_id]["user_scripts_enabled"], True)
        self.assertIs(st2[unp_id]["newAllowFileAccess"], True)
        self.assertIn("userScripts", st2[unp_id]["runtime_granted_permissions"]["api"])
        self.assertIs(sp2_after["extensions"]["ui"]["developer_mode"], True)
        self.assertIs(sp2_after["account_values"]["extensions"]["ui"]["developer_mode"], True)

        # Plain Preferences: ghost shortcut reclaimed, vm_beta removed from external_uninstalls
        pf2_after = json.loads((tgt_p2 / "Preferences").read_text(encoding="utf-8"))
        self.assertNotIn(vm_beta, pf2_after["extensions"].get("external_uninstalls") or [])
        self.assertEqual(pf2_after["extensions"]["commands"]["mac:Alt+Shift+V"]["extension"], vm_beta)

        # Sibling Profile 1: unacked [8192] entry cleaned up & re-signed, external_uninstalls populated, stale vm_beta.json deleted
        sp1_after = json.loads((tgt_p1 / "Secure Preferences").read_text(encoding="utf-8"))
        v_chk1 = mod._ChromiumSecurePrefsSigner.from_target(sp1_after, tgt_chr, mod.infer_chromium_browser_spec(tgt_chr), explicit_passphrase=pw)
        try:
            self.assertTrue(v_chk1.can_write and v_chk1.uses_macs and v_chk1.uses_enc_hashes)
        finally:
            v_chk1.close()
        self.assertNotIn(vm_beta, (sp1_after.get("extensions") or {}).get("settings") or {})
        # Acked kagi_id promoted to location=1 across BOTH Profile 2 and sibling Profile 1, and stale kagi_id.json deleted!
        self.assertEqual(st2[kagi_id]["location"], 1)
        self.assertIs(st2[kagi_id]["from_webstore"], True)
        self.assertNotIn("ack_external", st2[kagi_id])
        self.assertNotIn("external_first_run", st2[kagi_id])
        st1 = (sp1_after.get("extensions") or {}).get("settings") or {}
        self.assertEqual(st1[kagi_id]["location"], 1)
        self.assertIs(st1[kagi_id]["from_webstore"], True)
        self.assertNotIn("ack_external", st1[kagi_id])
        self.assertNotIn("external_first_run", st1[kagi_id])
        pf1_after = json.loads((tgt_p1 / "Preferences").read_text(encoding="utf-8"))
        self.assertIn(vm_beta, pf1_after["extensions"]["external_uninstalls"])
        self.assertNotIn(kagi_id, pf1_after["extensions"].get("external_uninstalls") or [])
        self.assertFalse(stale_vm_json.exists())
        self.assertFalse(stale_kagi_json.exists())

        # 4. Atomic rollback restores Profile 2, sibling Profile 1, and External Extensions byte-for-byte
        mod.rollback_chromium_backup(tgt_p2, backup_dir=Path(rep26.backup_dir), quit_target=False, relaunch_target=False)
        self.assertEqual((tgt_p1 / "Preferences").read_bytes(), snap_p1_pref)
        self.assertEqual((tgt_p1 / "Secure Preferences").read_bytes(), snap_p1_sec)
        self.assertEqual((tgt_p2 / "Preferences").read_bytes(), snap_p2_pref)
        self.assertEqual((tgt_p2 / "Secure Preferences").read_bytes(), snap_p2_sec)
        self.assertTrue(stale_vm_json.is_file())
        self.assertTrue(stale_kagi_json.is_file())
        self.assertFalse((tgt_p2 / "Extensions" / lumno_id).exists())
        self.assertFalse((tgt_chr / "Migrated Unpacked Extensions" / unp_id).exists())

        # 5. Cross-engine Chromium -> Gecko (MV3 optional_permissions userScripts) -> .psb Bundle -> Multi-Profile Chromium sibling guard
        import unittest.mock
        import zipfile

        def _fake_amo_lk(slug_or_guid=None, search_name="", homepage_url="", crx_id=None):
            return {"guid": vm_gid, "slug": "violentmonkey", "version": "2.50.8"}

        def _fake_amo_dl(meta, dest_xpi):
            dest_xpi.parent.mkdir(parents=True, exist_ok=True)
            with zipfile.ZipFile(dest_xpi, "w") as zf:
                zf.writestr(
                    "manifest.json",
                    json.dumps({
                        "manifest_version": 3,
                        "name": "Violentmonkey",
                        "version": "2.50.8",
                        "optional_permissions": ["userScripts"],
                        "browser_specific_settings": {"gecko": {"id": vm_gid}},
                    }),
                )
            return True

        empty_p = {"gecko_by_id": {}, "gecko_by_name": {}, "gecko_by_hp": {}, "crx_by_id": {}, "crx_by_name": {}, "crx_by_hp": {}}
        with unittest.mock.patch.object(mod, "_get_local_peer_extension_index", return_value=empty_p), \
             unittest.mock.patch.object(mod, "_lookup_amo_addon", side_effect=_fake_amo_lk), \
             unittest.mock.patch.object(mod, "_download_verified_amo_xpi", side_effect=_fake_amo_dl):
            mod.run_universal_session_migration(
                source_selector=str(src_chr),
                target_selector=str(self.zen_root),
                selected_base_domains=[],
                include_cookies=False,
                include_local_storage=False,
                include_extensions=True,
                selected_extension_ids=[vm_beta],
                dry_run=False,
            )
            ep_g = mod._read_gecko_extension_preferences(self.zen_prof_dir)
            self.assertIn("userScripts", ep_g[vm_gid]["permissions"])
            self.assertIn("internal:privateBrowsingAllowed", ep_g[vm_gid]["permissions"])

            bdl_us = mod.export_sessions_to_bundle_dict(
                source_selector=str(self.zen_root),
                selected_base_domains=[],
                include_cookies=False,
                include_local_storage=False,
                include_extensions=True,
            )
            self.assertTrue(bdl_us["extensions"][0]["allow_user_scripts"])

            cross_chr = self.root / "CrossMultiChr"
            for pn in ("Default", "Profile 2"):
                self._create_arc_db(cross_chr / pn / "Network" / "Cookies", [])
                (cross_chr / pn / "Preferences").write_text("{}", encoding="utf-8")
            (cross_chr / "Local State").write_text(
                json.dumps({"profile": {"info_cache": {"Default": {"name": "Main"}, "Profile 2": {"name": "Work"}}}}),
                encoding="utf-8",
            )
            mod.run_universal_session_migration(
                bundle_data=bdl_us,
                target_selector=str(cross_chr),
                target_profile_selector="Profile 2",
                selected_base_domains=[],
                include_cookies=False,
                include_local_storage=False,
                include_extensions=True,
                dry_run=False,
            )
            sib_def_pf = json.loads((cross_chr / "Default" / "Preferences").read_text(encoding="utf-8"))
            self.assertIn("jinjaccalgkegednnccohejagnlnfdag", sib_def_pf["extensions"]["external_uninstalls"])

    def test_27_four_way_open_tabs_snss_zen_sessionstore_bundle_rollback_and_lumno_conflict_guard(self) -> None:
        """Verify 4-way open tab migration (SNSS v3 <-> Firefox/Zen jsonlz4 <-> .psb bundle), atomic rollback, and Lumno anti-conflict guard."""
        now_us = int(time.time() * 1_000_000)
        lumno_id = "nggfkkbmogmadfoikakkfegkoilfcfao"
        vm_crx = "jinjaccalgkegednnccohejagnlnfdag"
        vm_gid = "{aecec67f-0d10-4fa7-b7c7-609a2db280cf}"
        vm_uuid = "11111111-2222-3333-4444-555555555555"
        lumno_g_uuid = "aaaaaaaa-bbbb-cccc-dddd-eeeeeeeeeeee"

        # 1. Build Source Chromium ("Tabbit"-like) with SNSS v3 tabs (pinned + unpinned + group + ext URL + NTP) & Lumno extension
        src_chr = self.root / "TabSrcChr"
        src_p0 = src_chr / "Default"
        self._create_arc_db(src_p0 / "Network" / "Cookies", [])
        (src_chr / "Local State").write_text(
            json.dumps({"profile": {"info_cache": {"Default": {"name": "Main"}}}}),
            encoding="utf-8",
        )
        src_tabs_seed = [
            mod.MigratedTabItem(
                url="https://github.com/0-V-linuxdo/browser-sessions",
                title="browser-sessions",
                pinned=True,
                window_index=0,
                tab_index=0,
                group_title="AI & Dev",
                group_color="blue",
                last_accessed_ms=now_us // 1000,
            ),
            mod.MigratedTabItem(
                url="https://www.xiaohongshu.com/explore",
                title="小红书",
                pinned=True,
                window_index=0,
                tab_index=1,
                last_accessed_ms=now_us // 1000,
            ),
            mod.MigratedTabItem(
                url="https://chat.deepseek.com/",
                title="DeepSeek",
                pinned=True,
                window_index=0,
                tab_index=2,
                last_accessed_ms=now_us // 1000,
            ),
            mod.MigratedTabItem(
                url="https://gemini.google.com/app",
                title="Google Gemini",
                pinned=False,
                active=True,
                window_index=0,
                tab_index=3,
                group_title="AI & Dev",
                group_color="blue",
                last_accessed_ms=now_us // 1000,
            ),
            mod.MigratedTabItem(
                url=f"chrome-extension://{vm_crx}/options/index.html",
                title="Violentmonkey",
                pinned=False,
                window_index=1,
                tab_index=0,
                last_accessed_ms=now_us // 1000,
            ),
            mod.MigratedTabItem(
                url="chrome://extensions/",
                title="扩展程序",
                pinned=False,
                window_index=1,
                tab_index=1,
                last_accessed_ms=now_us // 1000,
            ),
        ]
        (src_p0 / "Sessions").mkdir(parents=True, exist_ok=True)
        (src_p0 / "Sessions" / "Session_13443175000000000").write_bytes(
            mod.build_chromium_snss_v3_session_bytes(src_tabs_seed, now_us=now_us)
        )
        read_back_src = mod.read_chromium_profile_open_tabs(src_p0)
        self.assertEqual([t.url for t in read_back_src], [t.url for t in src_tabs_seed])
        self.assertEqual([t.pinned for t in read_back_src], [True, True, True, False, False, False])
        self.assertEqual(read_back_src[0].group_title, "AI & Dev")

        lum_dir = src_p0 / "Extensions" / lumno_id / "1.5.1_0"
        (lum_dir / "_metadata").mkdir(parents=True, exist_ok=True)
        (lum_dir / "manifest.json").write_text(
            json.dumps({"manifest_version": 3, "name": "Lumno | Command Bar & New Tab", "version": "1.5.1", "permissions": ["tabs", "storage", "tabGroups"]}),
            encoding="utf-8",
        )
        (lum_dir / "_metadata" / "verified_contents.json").write_text('[{"signed_content":{}}]', encoding="utf-8")
        (src_p0 / "Preferences").write_text(json.dumps({"extensions": {"pinned_extensions": [lumno_id]}}), encoding="utf-8")
        (src_p0 / "Secure Preferences").write_text(
            json.dumps({"extensions": {"settings": {lumno_id: {"state": 1, "location": 1, "path": f"{lumno_id}/1.5.1_0", "from_webstore": True}}}}),
            encoding="utf-8",
        )
        mod._write_chromium_json_leveldb_dir(
            src_p0 / "Local Extension Settings" / lumno_id,
            {
                mod._LUMNO_PINNED_RECOVERY_KEY: True,
                mod._LUMNO_PINNED_SNAPSHOT_KEY: mod._build_lumno_pinned_snapshot_payload(src_tabs_seed, now_ms=now_us // 1000),
            },
            conflict_policy="overwrite",
        )

        # 2. Mode A: Migrating Lumno extension with include_tabs=False MUST align Lumno snapshot to target's OWN pinned tabs (zero source tab leak!)
        tgt_chr = self.root / "TabTgtChr"
        tgt_p2 = tgt_chr / "Profile 2"
        self._create_arc_db(tgt_p2 / "Network" / "Cookies", [])
        (tgt_chr / "Local State").write_text(
            json.dumps({"profile": {"info_cache": {"Profile 2": {"name": "Work"}}}}),
            encoding="utf-8",
        )
        (tgt_p2 / "Preferences").write_text(json.dumps({"profile": {"name": "Work"}}), encoding="utf-8")
        tgt_existing_tabs = [
            mod.MigratedTabItem(url="https://claude.ai/new", title="Claude", pinned=True, window_index=0, tab_index=0),
        ]
        (tgt_p2 / "Sessions").mkdir(parents=True, exist_ok=True)
        (tgt_p2 / "Sessions" / "Session_13443174000000000").write_bytes(
            mod.build_chromium_snss_v3_session_bytes(tgt_existing_tabs, now_us=now_us - 5_000_000)
        )
        mod.run_universal_session_migration(
            source_selector=str(src_chr),
            target_selector=str(tgt_chr),
            target_profile_selector="Profile 2",
            selected_base_domains=[],
            include_cookies=False,
            include_local_storage=False,
            include_extensions=True,
            include_tabs=False,
            dry_run=False,
        )
        lum_cfg_a = mod.read_chromium_extension_config(tgt_p2, lumno_id)["storage_local"]
        self.assertEqual(lum_cfg_a[mod._LUMNO_PINNED_SNAPSHOT_KEY]["urls"], ["https://claude.ai/new"])

        # 3. Mode B: Seed target with login-redirected twin pinned URLs (rednote.com <-> xiaohongshu.com & GitHub return_to),
        #    run --only-tabs --conflict skip, verify zero duplicate pinned tabs + Lumno snapshot 1:1 sync + atomic rollback!
        redirect_twins = [
            mod.MigratedTabItem(
                url="https://www.rednote.com/login?redirectPath=https%3A%2F%2Fwww.xiaohongshu.com%2Fexplore",
                title="小红书登录",
                pinned=True,
                window_index=0,
                tab_index=0,
            ),
            mod.MigratedTabItem(
                url="https://github.com/login?return_to=%2F0-V-linuxdo%2Fbrowser-sessions",
                title="Sign in to GitHub",
                pinned=True,
                window_index=0,
                tab_index=1,
            ),
        ]
        for old_s in (tgt_p2 / "Sessions").glob("Session_*"):
            old_s.unlink()
        twin_snss_bytes = mod.build_chromium_snss_v3_session_bytes(redirect_twins, now_us=now_us - 2_000_000)
        (tgt_p2 / "Sessions" / "Session_13443174500000000").write_bytes(twin_snss_bytes)
        mod._sync_chromium_lumno_pinned_snapshot(tgt_p2, redirect_twins, now_ms=(now_us - 2_000_000) // 1000)
        pre_only_tabs_pref = (tgt_p2 / "Preferences").read_bytes()

        rc_skip = mod.main([
            "--source", str(src_chr),
            "--target", str(tgt_chr),
            "--target-profile", "Profile 2",
            "import", "--only-tabs", "--conflict", "skip", "-y",
        ])
        self.assertEqual(rc_skip, 0)
        merged_chr_tabs = mod.read_chromium_profile_open_tabs(tgt_p2)
        merged_pinned_urls = [t.url for t in merged_chr_tabs if t.pinned]
        self.assertEqual(
            merged_pinned_urls,
            [
                "https://www.rednote.com/login?redirectPath=https%3A%2F%2Fwww.xiaohongshu.com%2Fexplore",
                "https://github.com/login?return_to=%2F0-V-linuxdo%2Fbrowser-sessions",
                "https://chat.deepseek.com/",
            ],
        )
        self.assertIn("https://gemini.google.com/app", [t.url for t in merged_chr_tabs if not t.pinned])
        pf_after_tabs = json.loads((tgt_p2 / "Preferences").read_text(encoding="utf-8"))
        self.assertEqual(pf_after_tabs["session"]["restore_on_startup"], 1)
        self.assertEqual(pf_after_tabs["profile"]["exit_type"], "Normal")
        lum_cfg_b = mod.read_chromium_extension_config(tgt_p2, lumno_id)["storage_local"]
        self.assertEqual(lum_cfg_b[mod._LUMNO_PINNED_SNAPSHOT_KEY]["urls"], merged_pinned_urls)

        # Atomic rollback of --only-tabs restores Sessions/Session_*, Preferences, AND Lumno storage!
        mod.rollback_any_target(str(tgt_chr), target_profile_selector="Profile 2")
        self.assertEqual((tgt_p2 / "Preferences").read_bytes(), pre_only_tabs_pref)
        self.assertEqual([t.url for t in mod.read_chromium_profile_open_tabs(tgt_p2)], [t.url for t in redirect_twins])
        lum_cfg_rb = mod.read_chromium_extension_config(tgt_p2, lumno_id)["storage_local"]
        self.assertEqual(lum_cfg_rb[mod._LUMNO_PINNED_SNAPSHOT_KEY]["urls"], [t.url for t in redirect_twins])

        # Overwrite mode purges stale Sessions_Encrypted/ and preserves tab group metadata in Lumno snapshot
        (tgt_p2 / "Sessions_Encrypted").mkdir(parents=True, exist_ok=True)
        (tgt_p2 / "Sessions_Encrypted" / "Session_13443174600000000").write_bytes(b"encrypted_dummy")
        rep_ow = mod.run_universal_session_migration(
            source_selector=str(src_chr),
            target_selector=str(tgt_chr),
            target_profile_selector="Profile 2",
            selected_base_domains=[],
            include_cookies=False,
            include_local_storage=False,
            include_tabs=True,
            conflict_policy="overwrite",
            dry_run=False,
        )
        self.assertEqual(rep_ow.summary_totals()["tabs_written"], 6)
        self.assertEqual(rep_ow.summary_totals()["tabs_pinned_written"], 3)
        self.assertEqual(rep_ow.summary_totals()["lumno_snapshot_synced"], 1)
        self.assertEqual(list((tgt_p2 / "Sessions_Encrypted").glob("Session_*")), [])
        lum_snap_ow = mod.read_chromium_extension_config(tgt_p2, lumno_id)["storage_local"][mod._LUMNO_PINNED_SNAPSHOT_KEY]
        self.assertEqual(lum_snap_ow["urls"], [t.url for t in src_tabs_seed if t.pinned])
        self.assertEqual(lum_snap_ow["entries"][0]["group"], {"title": "AI & Dev", "color": "blue"})

        # 4. Cross-engine Chromium -> Zen/Gecko (zen-sessions.jsonlz4 + sessionstore.jsonlz4 + Gecko Lumno IDB sync + URL translation)
        zen_init_sess = {
            "spaces": [{"uuid": "ws-work-1", "name": "Work", "containerTabId": 2}],
            "tabs": [],
            "folders": [],
            "groups": [],
            "splitViewData": [],
            "lastCollected": (now_us // 1000) - 9000,
        }
        (self.zen_prof_dir / "zen-sessions.jsonlz4").write_bytes(
            mod.compress_mozlz4_literals(json.dumps(zen_init_sess).encode("utf-8"))
        )
        uuids_seed = {vm_gid: vm_uuid, "lumno@example.org": lumno_g_uuid}
        (self.zen_prof_dir / "prefs.js").write_text(
            f'user_pref("extensions.webextensions.uuids", {json.dumps(json.dumps(uuids_seed))});\n',
            encoding="utf-8",
        )
        zp_info = mod.select_zen_profile(mod.resolve_any_endpoint(str(self.zen_root)).gecko_profiles, None)
        mod._write_gecko_webext_storage_local_sqlite(
            zp_info,
            lumno_g_uuid,
            {
                mod._LUMNO_PINNED_RECOVERY_KEY: True,
                mod._LUMNO_PINNED_SNAPSHOT_KEY: {"version": 2, "urls": ["https://stale.example/"], "entries": [{"url": "https://stale.example/"}], "capturedAt": 1},
            },
            conflict_policy="overwrite",
            now_us=now_us - 10_000_000,
            idb_user_ver=27,
        )

        rep_c2g = mod.run_universal_session_migration(
            source_selector=str(src_chr),
            target_selector=str(self.zen_root),
            selected_base_domains=[],
            include_cookies=False,
            include_local_storage=False,
            include_tabs=True,
            single_container=2,
            dry_run=False,
        )
        self.assertEqual(rep_c2g.summary_totals()["tabs_written"], 6)
        self.assertEqual(rep_c2g.summary_totals()["lumno_snapshot_synced"], 1)
        g_tabs_after = mod.read_gecko_profile_open_tabs(self.zen_prof_dir)
        g_urls_after = [t.url for t in g_tabs_after]
        self.assertIn(f"moz-extension://{vm_uuid}/options/index.html", g_urls_after)
        self.assertIn("about:addons", g_urls_after)
        self.assertEqual([t.url for t in g_tabs_after if t.pinned], [t.url for t in src_tabs_seed if t.pinned])
        self.assertTrue((self.zen_prof_dir / "sessionstore.jsonlz4").is_file())
        self.assertTrue((self.zen_prof_dir / "zen-sessions-backup" / "clean.jsonlz4").is_file())
        prefs_txt = (self.zen_prof_dir / "prefs.js").read_text(encoding="utf-8")
        self.assertIn('user_pref("browser.sessionstore.resume_session_once", true);', prefs_txt)
        self.assertIn('user_pref("zen.window-sync.enabled", true);', prefs_txt)
        g_lum_cfg = mod.read_gecko_extension_config(self.zen_prof_dir, "lumno@example.org", lumno_g_uuid)["storage_local"]
        self.assertEqual(g_lum_cfg[mod._LUMNO_PINNED_SNAPSHOT_KEY]["urls"], [t.url for t in src_tabs_seed if t.pinned])

        # 5. Zen/Gecko -> Encrypted .psb Bundle (--only-tabs) -> CLI `tabs` -> HTTP `/api/scan` & `/api/tabs` -> Fresh Chromium
        psb_tabs = self.root / "only-tabs.psb"
        self.assertEqual(
            mod.main(["--source", str(self.zen_root), "export", "-o", str(psb_tabs), "--only-tabs", "--bundle-passphrase", "tab-secret"]),
            0,
        )
        import io
        import contextlib
        buf_tabs = io.StringIO()
        with contextlib.redirect_stdout(buf_tabs):
            rc_t = mod.main(["--from-bundle", str(psb_tabs), "--bundle-passphrase", "tab-secret", "tabs", "--only-pinned", "--json"])
        self.assertEqual(rc_t, 0)
        cli_pinned = json.loads(buf_tabs.getvalue())
        self.assertEqual(len(cli_pinned), 3)

        srv_t, tok_t = mod.create_gui_http_server(arc_path=str(src_chr), zen_path=str(self.zen_root), port=0)
        th_t = threading.Thread(target=srv_t.serve_forever, daemon=True)
        th_t.start()
        try:
            pt = srv_t.server_address[1]
            scan_req = urllib.request.Request(
                f"http://127.0.0.1:{pt}/api/scan",
                data=b"{}",
                headers={"Content-Type": "application/json", "X-C2F-Token": tok_t},
                method="POST",
            )
            scan_res = json.loads(urllib.request.urlopen(scan_req, timeout=5).read().decode("utf-8"))
            self.assertEqual(scan_res["rows"][0]["open_tabs_count"], 6)
            self.assertEqual(scan_res["rows"][0]["pinned_tabs_count"], 3)
            tabs_req = urllib.request.Request(
                f"http://127.0.0.1:{pt}/api/tabs",
                data=b"{}",
                headers={"Content-Type": "application/json", "X-C2F-Token": tok_t},
                method="POST",
            )
            tabs_res = json.loads(urllib.request.urlopen(tabs_req, timeout=5).read().decode("utf-8"))
            self.assertEqual(len(tabs_res["tabs"]), 6)
        finally:
            srv_t.shutdown()
            srv_t.server_close()

        fresh_chr = self.root / "FreshRoundtripChr"
        self._create_arc_db(fresh_chr / "Default" / "Network" / "Cookies", [])
        (fresh_chr / "Default" / "Preferences").write_text("{}", encoding="utf-8")
        self.assertEqual(
            mod.main([
                "--from-bundle", str(psb_tabs),
                "--bundle-passphrase", "tab-secret",
                "--target", str(fresh_chr),
                "import", "--only-tabs", "-y",
            ]),
            0,
        )
        rt_tabs = mod.read_chromium_profile_open_tabs(fresh_chr / "Default")
        rt_urls = [t.url for t in rt_tabs]
        self.assertIn(f"chrome-extension://{vm_crx}/options/index.html", rt_urls)
        self.assertIn("chrome://extensions/", rt_urls)
        self.assertEqual([t.url for t in rt_tabs if t.pinned], [t.url for t in src_tabs_seed if t.pinned])
        self.assertTrue((self.zen_prof_dir / "sessionCheckpoints.json").is_file())
        self.assertTrue(json.loads((self.zen_prof_dir / "sessionCheckpoints.json").read_text(encoding="utf-8"))["quit-application"])

        # 6. Audit hardening checks: >12,000 CJK char URL SNSS v3 framing, ?q= search safety, /u/0 vs /u/1 multi-account, pre-launch Lumno
        self.assertNotEqual(
            mod._canonicalize_tab_dedup_url("https://www.google.com/search?q=https://example.com"),
            mod._canonicalize_tab_dedup_url("https://example.com"),
        )
        self.assertNotEqual(
            mod._canonicalize_tab_dedup_url("https://mail.google.com/mail/u/0/#inbox"),
            mod._canonicalize_tab_dedup_url("https://mail.google.com/mail/u/1/#inbox"),
        )
        long_cjk_tab = mod.MigratedTabItem(
            url="https://example.com/search?kw=" + ("测试标签迁移" * 3000),
            title="超长标题" * 300,
            pinned=True,
        )
        long_snss = mod.build_chromium_snss_v3_session_bytes([long_cjk_tab], now_us=now_us)
        self.assertGreater(len(long_snss), 16000)
        (fresh_chr / "Default" / "Extensions" / lumno_id / "1.5.1_0").mkdir(parents=True, exist_ok=True)
        self.assertTrue(mod._sync_chromium_lumno_pinned_snapshot(fresh_chr / "Default", rt_tabs, now_ms=now_us // 1000))
        fresh_lum_snap = mod.read_chromium_extension_config(fresh_chr / "Default", lumno_id)["storage_local"][mod._LUMNO_PINNED_SNAPSHOT_KEY]
        self.assertEqual(fresh_lum_snap["urls"], [t.url for t in src_tabs_seed if t.pinned])

    def test_28_dual_mode_step_by_step_wizard_and_geek_workbench_parity(self) -> None:
        """Verify Dual-Mode Step-by-Step Beginner Wizard + Geek Workbench 1:1 sync, persistence, and zero-jargon UX."""
        import html.parser
        import re
        import subprocess

        rendered = mod.GUI_TEMPLATE.replace("__CSRF_TOKEN__", json.dumps("tok-v0220")).replace("__TOOL_VERSION__", mod.TOOL_VERSION)
        self.assertNotIn("linear-gradient", rendered)
        self.assertNotIn("radial-gradient", rendered)
        self.assertNotIn("conic-gradient", rendered)
        self.assertEqual(re.findall(r"[\U0001F300-\U0001FAFF\u2600-\u27BF]", rendered), [])

        class _StrictIdAudit(html.parser.HTMLParser):
            def __init__(self) -> None:
                super().__init__()
                self.ids: list[str] = []

            def handle_starttag(self, tag: str, attrs) -> None:
                for k, v in attrs:
                    if k == "id" and v:
                        self.ids.append(v)

        aud = _StrictIdAudit()
        aud.feed(rendered)
        dup_ids = sorted({x for x in aud.ids if aud.ids.count(x) > 1})
        self.assertEqual(dup_ids, [], f"Duplicate HTML IDs: {dup_ids}")
        html_id_set = set(aud.ids)
        scripts = re.findall(r"<script\b[^>]*>(.*?)</script>", rendered, flags=re.S | re.I)
        all_js = "\n".join(scripts)
        js_id_set = set(re.findall(r'getElementById\(\s*["\']([^"\']+)["\']\s*\)', all_js))
        self.assertEqual(html_id_set, js_id_set, f"1:1 ID mismatch: html-js={sorted(html_id_set - js_id_set)}, js-html={sorted(js_id_set - html_id_set)}")

        jsc_bin = Path("/System/Library/Frameworks/JavaScriptCore.framework/Versions/Current/Helpers/jsc")
        if not jsc_bin.is_file():
            return

        main_js = scripts[-1]
        id_tags = re.findall(r"<([a-zA-Z0-9]+)\b[^>]*\bid=\"([^\"]+)\"[^>]*>", rendered)
        harness = f"""
const __ID_TAGS__ = {json.dumps(id_tags)};
const __MAIN_JS__ = {json.dumps(main_js)};
function makeStorage() {{
  const m = Object.create(null);
  return {{
    getItem: function(k) {{ return Object.prototype.hasOwnProperty.call(m, k) ? m[k] : null; }},
    setItem: function(k, v) {{ m[String(k)] = String(v); }},
    removeItem: function(k) {{ delete m[String(k)]; }}
  }};
}}
function bootHarness(localStore, searchQs) {{
  const byId = Object.create(null);
  const reqs = [];
  let promptReply = null;
  function makeCl() {{
    const s = new Set();
    return {{
      add: function() {{ for (let i = 0; i < arguments.length; i++) s.add(String(arguments[i])); }},
      remove: function() {{ for (let i = 0; i < arguments.length; i++) s.delete(String(arguments[i])); }},
      toggle: function(c, f) {{ const n = f === undefined ? !s.has(c) : Boolean(f); if (n) s.add(c); else s.delete(c); return n; }},
      contains: function(c) {{ return s.has(c); }},
      _reset: function(v) {{ s.clear(); String(v || "").split(/\\s+/).filter(Boolean).forEach(function(x) {{ s.add(x); }}); }}
    }};
  }}
  function makeEl(tag, id) {{
    const ls = Object.create(null), at = Object.create(null), cl = makeCl();
    const el = {{
      tagName: String(tag || "DIV").toUpperCase(), id: id || "", hidden: false, disabled: false,
      checked: id !== "includeTabs" && id !== "wizCatTabsCheck", indeterminate: false, textContent: "", title: "",
      dataset: Object.create(null), style: Object.create(null), children: [], classList: cl, _html: "", _val: "",
      set className(v) {{ cl._reset(v); }}, get className() {{ return ""; }},
      set innerHTML(v) {{
        this._html = String(v == null ? "" : v); this.children = [];
        const cbM = /class="profCheck"\\s+value="([^"]*)"/.exec(this._html);
        if (cbM) {{ const c = makeEl("INPUT", ""); c._val = cbM[1]; c.checked = /\\bchecked\\b/.test(this._html); this._profCb = c; this.children.push(c); }}
      }},
      get innerHTML() {{ return this._html; }},
      appendChild: function(c) {{ this.children.push(c); return c; }}, remove: function() {{}},
      focus: function() {{}}, blur: function() {{}}, scrollIntoView: function() {{}},
      setAttribute: function(k, v) {{ at[k] = String(v); }}, getAttribute: function(k) {{ return at[k] || null; }},
      addEventListener: function(t, f) {{ (ls[t] = ls[t] || []).push(f); }},
      dispatchEvent: function(ev) {{ const e = ev || {{}}; if (!e.target) e.target = this; e.preventDefault = function(){{}}; e.stopPropagation = function(){{}}; (ls[e.type] || []).forEach(function(fn) {{ fn.call(el, e); }}); }},
      click: function() {{ this.dispatchEvent({{ type: "click", target: this }}); }},
      querySelector: function() {{ return this._profCb || null; }}, closest: function() {{ return null; }},
      get options() {{ return this.tagName === "SELECT" ? this.children : undefined; }},
      get selectedIndex() {{ return 0; }},
      get value() {{ return (this.tagName === "SELECT" && this.children.length) ? (this._val || this.children[0].value) : this._val; }},
      set value(v) {{ this._val = String(v == null ? "" : v); }}
    }};
    if (id) byId[id] = el;
    return el;
  }}
  __ID_TAGS__.forEach(function(p) {{
    const e = makeEl(p[0], p[1]);
    if (p[1] === "conflictPolicy") e._val = "overwrite";
    if (p[1] === "siteSort" || p[1] === "extSort") e._val = "recommended";
  }});
  const docEl = makeEl("HTML", "");
  const document = {{
    documentElement: docEl, body: makeEl("BODY", ""), activeElement: makeEl("BODY", ""),
    createElement: function(t) {{ return makeEl(t, ""); }},
    getElementById: function(id) {{ if (!byId[id]) throw new Error("Missing #" + id); return byId[id]; }},
    querySelectorAll: function(sel) {{
      if (sel.indexOf(".profCheck") >= 0) return (byId["profilesStrip"].children || []).map(function(c) {{ return c._profCb; }}).filter(function(c) {{ return c && (sel === ".profCheck" || c.checked); }});
      return [];
    }},
    addEventListener: function() {{}}
  }};
  function fetch(url, opts) {{
    const body = (opts && opts.body) ? JSON.parse(opts.body) : {{}};
    return new Promise(function(res) {{ reqs.push({{ url: url, body: body, resolve: function(obj) {{ res({{ ok: true, status: 200, text: function() {{ return Promise.resolve(JSON.stringify(obj)); }} }}); }} }}); }});
  }}
  const win = {{
    innerWidth: 1440, innerHeight: 900, location: {{ search: searchQs || "", pathname: "/", hash: "" }},
    history: {{ replaceState: function() {{}} }}, confirm: function() {{ return true; }},
    prompt: function() {{ return promptReply; }}, open: function() {{}}
  }};
  const fn = new Function("window","document","localStorage","sessionStorage","navigator","fetch","setTimeout","clearTimeout","URL","Blob","FileReader","TextDecoder",
    __MAIN_JS__ + "\\nreturn {{ getStep: function(){{ return wizardStep; }}, getMode: function(){{ return activeUiMode; }} }};");
  const api = fn(win, document, localStore, makeStorage(), {{}}, fetch, function(){{ return 1; }}, function(){{}}, {{ createObjectURL: function(){{ return "blob:1"; }}, revokeObjectURL: function(){{}} }}, function(){{}}, function(){{}}, function(){{}});
  return {{ byId: byId, docEl: docEl, reqs: reqs, api: api, setPrompt: function(v) {{ promptReply = v; }} }};
}}
function assert(c, m) {{ if (!c) throw new Error("WIZ28_FAIL: " + m); }}
async function tick() {{ for (let i = 0; i < 8; i++) await Promise.resolve(); }}
(async function() {{
  const store = makeStorage();
  const h = bootHarness(store, "");
  assert(h.api.getMode() === "wizard", "default mode must be wizard for non-geeks");
  assert(h.byId["wizardShell"].hidden === false && h.byId["geekShell"].hidden === true, "wizardShell visible, geekShell hidden");
  assert(h.api.getStep() === 1, "initial step is 1");

  const scanReq = h.reqs.shift();
  assert(scanReq.url === "/api/scan" && scanReq.body.lightweight === true, "Step 1 boot uses lightweight /api/scan");
  const bList = [{{ id: "arc", name: "Arc", engine: "chromium" }}, {{ id: "zen", name: "Zen Browser", engine: "gecko" }}];
  const makeDeferredScan = function(srcId, srcName, tgtId, tgtName) {{
    return {{
      viewer_browser_id: "zen", source_browsers: bList, target_browsers: bList,
      selected_source_id: srcId, selected_source_name: srcName, selected_target_id: tgtId, selected_target_name: tgtName,
      selected_zen_path: "/z/def", zen_running: false, counts_deferred: true,
      zen_profiles: [{{ name: "Default", path: "/z/def", schema_version: 16, running: false }}],
      rows: [{{ dir_name: "Default", display_name: "Personal", spaces: [], total_rows: 0, encrypted_rows: 0, ls_origins_count: 0, ls_keys_count: 0, open_tabs_count: 0, pinned_tabs_count: 0, counts_deferred: true, user_context_id: 0, container_name: "Default", match_reason: "m", needs_creation: false }}]
    }};
  }};
  scanReq.resolve(makeDeferredScan("arc", "Arc", "zen", "Zen Browser"));
  await tick();
  assert(h.reqs.length === 0, "Step 1 MUST NOT eagerly fetch /api/sites or /api/extensions");
  assert(h.byId["wizSourceProfileHint"].textContent.indexOf("按需读取") !== -1, "Step 1 single-profile hint reflects deferred on-demand reading instead of 0 records");

  assert(h.byId["wizSourceBrowserList"].innerHTML.indexOf("Arc") !== -1, "Step 1 lists Arc");
  assert(h.byId["wizTargetBrowserList"].innerHTML.indexOf("Zen Browser") !== -1, "Step 1 lists Zen Browser");
  assert(!h.byId["wizNextBtn"].disabled, "Step 1 Next button enabled after lightweight scan");

  // Non-blocking preemptible browser switching on Step 1: controls NEVER lock during scan, and rapid second click supersedes in-flight scan
  h.byId["wizSwapBtn"].click();
  const staleSwapScan = h.reqs.shift();
  assert(staleSwapScan.url === "/api/scan" && staleSwapScan.body.lightweight === true && staleSwapScan.body.source_browser === "zen", "first swap triggered lightweight scan for zen->arc");
  assert(!h.byId["wizSwapBtn"].disabled, "wizSwapBtn remains unlocked while Step 1 scan is in flight");
  assert(h.byId["wizSourceBrowserList"].innerHTML.indexOf(" disabled") === -1 && h.byId["wizTargetBrowserList"].innerHTML.indexOf(" disabled") === -1, "Step 1 browser cards remain clickable while scan is in flight");
  assert(h.byId["wizLoadingBar"].hidden === true, "Step 1 quiet scan suppresses wizLoadingBar banner on browser switch");
  // Immediately click swap again BEFORE staleSwapScan finishes!
  h.byId["wizSwapBtn"].click();
  const activeSwapScan = h.reqs.shift();
  assert(activeSwapScan.body.source_browser === "arc" && activeSwapScan.body.target_browser === "zen", "rapid second click immediately preempted back to arc->zen");
  staleSwapScan.resolve(makeDeferredScan("zen", "Zen Browser", "arc", "Arc"));
  await tick();
  activeSwapScan.resolve(makeDeferredScan("arc", "Arc", "zen", "Zen Browser"));
  await tick();
  assert(h.reqs.length === 0, "Step 1 browser switches triggered zero /api/sites or /api/extensions");
  assert(h.byId["wizFooterHint"].textContent.indexOf("Arc → Zen Browser") !== -1, "preempted route settled cleanly on Arc -> Zen Browser");

  // Step 1 -> Step 2 triggers On-Demand Reading, and clicking Back mid-read immediately cancels & returns control to Step 1
  h.byId["wizNextBtn"].click();
  assert(h.api.getStep() === 2, "advanced to Step 2");
  assert(h.byId["wizLoadingBar"].hidden === false, "Step 2 shows on-demand catalog loading indicator");
  assert(h.reqs.length === 3, "Step 2 launched parallel deferred-counts upgrade + /api/sites + /api/extensions");
  h.byId["wizPrevBtn"].click();
  assert(h.api.getStep() === 1 && h.byId["wizLoadingBar"].hidden === true, "clicking Back mid-read cancelled Step 2 loading and unlocked Step 1 immediately");
  while (h.reqs.length) h.reqs.shift().resolve({{ sites: [{{ base_domain: "cancelled.example", has_auth_signal: true, is_tracker_domain: false, non_waf_unpart_persistent_count: 1 }}], extensions: [], rows: [] }});
  await tick();

  // Step 1 -> Step 2 again: complete On-Demand Reading
  h.byId["wizNextBtn"].click();
  assert(h.api.getStep() === 2, "re-entered Step 2");
  assert(h.byId["wizPane2"].hidden === false && h.byId["wizPane1"].hidden === true, "Step 2 pane visible");
  const drainByUrl = function(u) {{
    for (let i = 0; i < h.reqs.length; i++) {{
      if (h.reqs[i].url === u) return h.reqs.splice(i, 1)[0];
    }}
    throw new Error("Missing on-demand req " + u);
  }};
  const fullScanReq = drainByUrl("/api/scan");
  assert(fullScanReq.body.lightweight === false, "Step 2 upgrades deferred counts with lightweight=false");
  fullScanReq.resolve({{
    viewer_browser_id: "zen", source_browsers: bList, target_browsers: bList,
    selected_source_id: "arc", selected_source_name: "Arc", selected_target_id: "zen", selected_target_name: "Zen Browser",
    selected_zen_path: "/z/def", zen_running: false, counts_deferred: false,
    zen_profiles: [{{ name: "Default", path: "/z/def", schema_version: 16, running: false }}],
    rows: [{{ dir_name: "Default", display_name: "Personal", spaces: [], total_rows: 10, encrypted_rows: 10, ls_origins_count: 2, ls_keys_count: 4, open_tabs_count: 5, pinned_tabs_count: 2, user_context_id: 0, container_name: "Default", match_reason: "m", needs_creation: false }}]
  }});
  drainByUrl("/api/sites").resolve({{
    sites: [
      {{ base_domain: "github.com", has_auth_signal: true, is_tracker_domain: false, non_waf_unpart_persistent_count: 3, ls_key_count: 2, zen_existing_count: 0, zen_ls_key_count: 0, hosts: ["github.com", "gist.github.com"] }},
      {{ base_domain: "docs.example", has_auth_signal: false, is_tracker_domain: false, non_waf_unpart_persistent_count: 1, ls_key_count: 0, zen_existing_count: 2, zen_ls_key_count: 0, hosts: ["docs.example"] }}
    ]
  }});
  drainByUrl("/api/extensions").resolve({{
    extensions: [
      {{ ext_key: "vm", name: "Violentmonkey", version: "2.28.0", source_engine: "chromium", source_id: "jinjaccalgkegednnccohejagnlnfdag", target_engine: "gecko", target_id: "{{aecec67f-0d10-4fa7-b7c7-609a2db280cf}}", can_migrate: true, enabled: true, has_config: true, storage_local_count: 4, storage_sync_count: 0, idb_item_count: 2, target_installed: false, source_profiles: ["Default"] }}
    ]
  }});
  await tick();
  assert(h.byId["wizCatSitesBadge"].textContent.indexOf("已选 2 / 2") !== -1, "Step 2 shows 2/2 sites selected");
  assert(h.byId["wizCatExtsBadge"].textContent.indexOf("已选 1 / 1") !== -1, "Step 2 shows 1/1 ext selected");
  assert(h.byId["wizCatTabsBadge"].textContent.indexOf("共 5 个网页") !== -1, "Step 2 upgraded open tab count on demand");
  assert(h.byId["wizCatTabsCheck"].checked === false, "tabs opt-in unchecked by default");

  // Alphabetical domain sort (A -> Z & Z -> A) in Wizard Step 2 picker + 1:1 sync & persistence with Geek #siteSort
  const listHtmlRec = h.byId["wizPickerList"].innerHTML;
  assert(listHtmlRec.indexOf("github.com") < listHtmlRec.indexOf("docs.example"), "default recommended sort places signed-in github.com before docs.example");
  h.byId["wizPickerSort"].value = "alpha";
  h.byId["wizPickerSort"].dispatchEvent({{ type: "change", target: h.byId["wizPickerSort"] }});
  const listHtmlAlpha = h.byId["wizPickerList"].innerHTML;
  assert(listHtmlAlpha.indexOf("docs.example") < listHtmlAlpha.indexOf("github.com"), "alpha sort (A -> Z) places docs.example before github.com");
  assert(h.byId["siteSort"].value === "alpha", "Wizard picker sort synced Geek #siteSort=alpha");
  h.byId["wizPickerSort"].value = "alpha_desc";
  h.byId["wizPickerSort"].dispatchEvent({{ type: "change", target: h.byId["wizPickerSort"] }});
  const listHtmlAlphaDesc = h.byId["wizPickerList"].innerHTML;
  assert(listHtmlAlphaDesc.indexOf("github.com") < listHtmlAlphaDesc.indexOf("docs.example") && h.byId["siteSort"].value === "alpha_desc", "alpha_desc sort (Z -> A) reverses domain order");
  h.byId["wizPickerSort"].value = "alpha";
  h.byId["wizPickerSort"].dispatchEvent({{ type: "change", target: h.byId["wizPickerSort"] }});

  // Step 2 -> Step 1 -> Step 2 without changing browsers/profiles hits cache (0 network requests!)
  h.byId["wizPrevBtn"].click();
  assert(h.api.getStep() === 1, "returned to Step 1");
  h.byId["wizNextBtn"].click();
  await tick();
  assert(h.api.getStep() === 2 && h.reqs.length === 0, "re-entering Step 2 with unchanged route+profiles reused cached catalog with 0 fetches");

  // Contextual Select All / Invert / Clear disabled states + Invert + custom subset stash/restore + Shift+Click range + dormant Ext Invert
  assert(h.byId["wizPickerSelectAllBtn"].disabled === true && h.byId["wizPickerInvertBtn"].disabled === false && h.byId["wizPickerClearBtn"].disabled === false, "when 2/2 sites selected, Select All is disabled while Invert and Clear are enabled");
  h.byId["wizPresetAuthBtn"].click();
  assert(h.byId["wizCatSitesBadge"].textContent.indexOf("已选 1 / 2") !== -1, "auth preset selected 1 auth site");
  assert(h.byId["wizPickerSelectAllBtn"].disabled === false && h.byId["wizPickerClearBtn"].disabled === false, "partial 1/2 site selection enables both Select All and Clear");
  h.byId["wizPickerInvertBtn"].click();
  assert(h.byId["wizCatSitesBadge"].textContent.indexOf("已选 1 / 2") !== -1 && h.byId["wizPickerList"].innerHTML.indexOf('data-wiz-domain="docs.example" checked') !== -1 && h.byId["wizPickerList"].innerHTML.indexOf('data-wiz-domain="github.com" checked') === -1, "Wizard picker Invert flipped github.com off and docs.example on");
  h.byId["wizPickerInvertBtn"].click();
  assert(h.byId["wizPickerList"].innerHTML.indexOf('data-wiz-domain="github.com" checked') !== -1 && h.byId["wizPickerList"].innerHTML.indexOf('data-wiz-domain="docs.example" checked') === -1, "second Invert restored github.com-only subset");

  // Uncheck #wizCatSitesCheck -> stashes custom 1/2 subset; re-check -> restores 1/2 subset instead of clobbering to 2/2
  h.byId["wizCatSitesCheck"].checked = false;
  h.byId["wizCatSitesCheck"].dispatchEvent({{ type: "change", target: h.byId["wizCatSitesCheck"] }});
  assert(h.byId["wizPickerClearBtn"].disabled === true && h.byId["wizPickerSelectAllBtn"].disabled === false, "when 0/2 sites selected, Clear is disabled");
  h.byId["wizCatSitesCheck"].checked = true;
  h.byId["wizCatSitesCheck"].dispatchEvent({{ type: "change", target: h.byId["wizCatSitesCheck"] }});
  assert(h.byId["wizCatSitesBadge"].textContent.indexOf("已选 1 / 2") !== -1 && h.byId["wizPickerList"].innerHTML.indexOf('data-wiz-domain="github.com" checked') !== -1, "re-checking wizCatSitesCheck restored stashed 1/2 custom subset");

  // Shift+Click range selection on #wizPickerList (alpha order: idx 0 = docs.example, idx 1 = github.com)
  h.byId["wizPickerClearBtn"].click();
  const mkWizSiteCb = function(idxStr, dom, ck) {{
    return {{ checked: ck, getAttribute: function(k) {{ return k === "data-wiz-idx" ? idxStr : (k === "data-wiz-domain" ? dom : null); }} }};
  }};
  h.byId["wizPickerList"].dispatchEvent({{ type: "change", target: mkWizSiteCb("0", "docs.example", true) }});
  h.byId["wizPickerList"].dispatchEvent({{ type: "change", target: mkWizSiteCb("0", "docs.example", false) }});
  assert(h.byId["wizCatSitesBadge"].textContent.indexOf("已选 0 / 2") !== -1, "anchor set at idx 0 with 0/2 selected");
  h.byId["wizPickerList"].dispatchEvent({{ type: "click", shiftKey: true }});
  h.byId["wizPickerList"].dispatchEvent({{ type: "change", target: mkWizSiteCb("1", "github.com", true) }});
  assert(h.byId["wizCatSitesBadge"].textContent.indexOf("已选 2 / 2") !== -1, "Shift+Click on idx 1 range-selected both idx 0 and idx 1");

  // Dormant Extensions (0/1 when wizCatExtsCheck unchecked) -> Invert must select 1/1 and auto-enable wizCatExtsCheck
  h.byId["wizCatSitesCheck"].checked = false;
  h.byId["wizCatSitesCheck"].dispatchEvent({{ type: "change", target: h.byId["wizCatSitesCheck"] }});
  h.byId["wizCatExtsCheck"].checked = false;
  h.byId["wizCatExtsCheck"].dispatchEvent({{ type: "change", target: h.byId["wizCatExtsCheck"] }});
  h.byId["wizPickerTabExts"].click();
  assert(h.byId["wizPickerTabExts"].textContent.indexOf("(0/1)") !== -1 && h.byId["wizPickerClearBtn"].disabled === true, "dormant extensions picker shows 0/1 with Clear disabled");
  h.byId["wizPickerInvertBtn"].click();
  assert(h.byId["wizPickerTabExts"].textContent.indexOf("(1/1)") !== -1 && h.byId["wizCatExtsCheck"].checked === true, "Invert on dormant Extensions (0/1) cleanly inverted to 1/1 and auto-enabled extensions");
  h.byId["wizPickerInvertBtn"].click();
  assert(h.byId["wizPickerTabExts"].textContent.indexOf("(0/1)") !== -1, "Invert on Extensions (1/1) flipped back to 0/1");
  h.byId["wizPickerTabSites"].click();
  assert(h.byId["wizNextBtn"].disabled === true, "Step 2 Next locked when 0 items chosen");
  h.byId["wizStepBtn3"].click();
  assert(h.api.getStep() === 2, "guard kept user on Step 2 when nothing chosen");

  // Re-enable sites & tabs, switch to Geek mode and back -> 100% live state sync + persistence
  h.byId["wizPresetAllBtn"].click();
  h.byId["wizCatExtsCheck"].checked = true;
  h.byId["wizCatExtsCheck"].dispatchEvent({{ type: "change", target: h.byId["wizCatExtsCheck"] }});
  h.byId["wizCatTabsCheck"].checked = true;
  h.byId["wizCatTabsCheck"].dispatchEvent({{ type: "change", target: h.byId["wizCatTabsCheck"] }});
  assert(h.byId["includeTabs"].checked === true, "Wizard tab toggle synced Geek #includeTabs");
  h.byId["uiModeGeekBtn"].click();
  assert(h.api.getMode() === "geek" && h.byId["geekShell"].hidden === false && h.byId["wizardShell"].hidden === true, "switched to Geek mode");
  const hGeekReload = bootHarness(store, "");
  assert(hGeekReload.api.getMode() === "geek" && hGeekReload.byId["siteSort"].value === "alpha", "localStorage persisted Geek mode and siteSort=alpha across reload");
  h.byId["uiModeWizardBtn"].click();
  assert(h.api.getMode() === "wizard", "switched back to Wizard mode");

  // Step 2 -> Step 3: policy & encrypted export empty-password guard
  h.byId["wizNextBtn"].click();
  assert(h.api.getStep() === 3, "advanced to Step 3");
  h.byId["wizPolNewerBtn"].click();
  assert(h.byId["conflictPolicy"].value === "newer", "Wizard policy card synced #conflictPolicy");
  h.setPrompt("   ");
  h.byId["wizExportPsbBtn"].click();
  assert(h.reqs.length === 0, "empty password blocked on explicit .psb wizard export");

  // Step 3 Dry-Run -> transitions to Step 4 -> Dry-to-Real Formal Import -> Two-Click Undo Rollback
  h.byId["wizDryRunBtn"].click();
  assert(h.api.getStep() === 4, "Dry-Run transitioned to Step 4");
  assert(h.byId["wizStateRunning"].hidden === false, "Step 4 running indicator visible");
  const dryReq = h.reqs.shift();
  assert(dryReq.url === "/api/import" && dryReq.body.dry_run === true && dryReq.body.conflict_policy === "newer" && dryReq.body.include_tabs === true, "dry-run payload synced");
  dryReq.resolve({{ dry_run: true, totals: {{ added: 3, updated: 0, ls_origins_written: 1, extensions_installed: 1, tabs_written: 5 }}, extension_results: [] }});
  await tick();
  assert(h.byId["wizStateDone"].hidden === false && h.byId["wizDryToRealBtn"].hidden === false, "Step 4 shows dry-run pass & promote CTA");

  h.byId["wizDryToRealBtn"].click();
  const impReq = h.reqs.shift();
  assert(impReq.url === "/api/import" && impReq.body.dry_run === false, "promote CTA sent formal import");
  impReq.resolve({{ dry_run: false, target_relaunched: false, has_extension_guide: true, manual_store_extensions: [{{ name: "ExtA" }}], backup_dir: "/tmp/bk1", totals: {{ added: 3, updated: 1, ls_origins_written: 1, extensions_installed: 1, tabs_written: 5 }}, extension_results: [] }});
  await tick();
  h.reqs.shift().resolve({{ viewer_browser_id: "zen", source_browsers: bList, target_browsers: bList, selected_source_id: "arc", selected_source_name: "Arc", selected_target_id: "zen", selected_target_name: "Zen Browser", selected_zen_path: "/z/def", zen_running: false, zen_profiles: [{{ name: "Default", path: "/z/def", schema_version: 16, running: false }}], rows: [{{ dir_name: "Default", display_name: "Personal", spaces: [], total_rows: 10, encrypted_rows: 10, ls_origins_count: 2, ls_keys_count: 4, open_tabs_count: 5, pinned_tabs_count: 2, user_context_id: 0, container_name: "Default", match_reason: "m", needs_creation: false }}] }});
  await tick();
  h.reqs.shift().resolve({{ sites: [] }});
  h.reqs.shift().resolve({{ extensions: [] }});
  await tick();
  assert(h.byId["wizExtGuideBox"].hidden === false, "Step 4 surfaced pending extension guide callout");
  assert(h.byId["wizOpenTargetBtn"].hidden === false, "Step 4 surfaced launch target button");
  assert(h.byId["wizNextBtn"].hidden === true, "Step 4 hides duplicate footer Back to Step 1 button when outcome is active");
  assert(h.byId["noticeHost"].classList.contains("is-wiz-done-quiet"), "Step 4 suppresses redundant top ok notice bar");
  assert(h.byId["wizDoneRouteMeta"].textContent.indexOf("Arc → Zen Browser") !== -1, "Step 4 hero displays source-to-target route breadcrumb");
  assert(h.byId["wizDoneStatusText"].textContent.indexOf("已完成并校验") !== -1, "Step 4 status pill displays verified state");
  assert(h.byId["wizFooterHint"].textContent.indexOf("已完成校验") !== -1, "Step 4 footer hint reflects post-migration verified summary");
  assert(h.byId["wizDoneVerifyNotes"].innerHTML.indexOf("wiz-verify-card") !== -1, "Step 4 verification notes rendered");

  h.byId["wizUndoBtn"].click();
  assert(h.byId["wizUndoBtnLabel"].textContent.indexOf("再次点击确认撤销还原") !== -1, "Wizard undo armed on first click");
  h.byId["wizUndoBtn"].click();
  const rbReq = h.reqs.shift();
  assert(rbReq.url === "/api/rollback", "second undo click invoked /api/rollback");
  rbReq.resolve({{ restored_from: "/tmp/bk1", target_relaunched: false }});
  await tick();
  h.reqs.shift().resolve({{
    viewer_browser_id: "zen", source_browsers: bList, target_browsers: bList,
    selected_source_id: "arc", selected_source_name: "Arc", selected_target_id: "zen", selected_target_name: "Zen Browser",
    selected_zen_path: "/z/def", zen_running: false, zen_profiles: [],
    rows: [
      {{ dir_name: "Default", display_name: "Personal", spaces: [], total_rows: 5, encrypted_rows: 5, ls_origins_count: 1, ls_keys_count: 1, open_tabs_count: 0, pinned_tabs_count: 0, user_context_id: 0, container_name: "Default", match_reason: "m", needs_creation: false }},
      {{ dir_name: "Profile 1", display_name: "Work", spaces: [], total_rows: 3, encrypted_rows: 3, ls_origins_count: 1, ls_keys_count: 1, open_tabs_count: 0, pinned_tabs_count: 0, user_context_id: 1, container_name: "Work", match_reason: "m", needs_creation: false }}
    ]
  }});
  await tick();
  while (h.reqs.length) h.reqs.shift().resolve({{ sites: [], extensions: [] }});
  await tick();
  assert(h.byId["wizDoneTitle"].textContent.indexOf("恢复原状") !== -1, "Step 4 confirmed rollback restore");
  h.byId["wizRestartBtn"].click();
  assert(h.api.getStep() === 1 && h.byId["wizProfQuickActions"].hidden === false && h.byId["geekProfQuickActions"].hidden === false, "multi-profile batch quick actions visible in both Guided Step 1 and Geek mode");
  assert(h.byId["wizProfSelectAllBtn"].disabled === true && h.byId["wizProfClearBtn"].disabled === false, "2/2 profiles checked disables Select All");
  h.byId["wizProfInvertBtn"].click();
  assert(h.byId["wizNextBtn"].disabled === true && h.byId["wizProfClearBtn"].disabled === true && h.byId["wizProfSelectAllBtn"].disabled === false, "profile Invert flipped 2/2 -> 0/2 and locked Step 1 Next");
  h.byId["wizProfInvertBtn"].click();
  assert(h.byId["wizNextBtn"].disabled === false && h.byId["wizProfSelectAllBtn"].disabled === true, "second profile Invert restored 2/2 profiles");
  print("JSC_V0220_DUAL_MODE_WIZARD_OK");
}})().catch(function(e) {{ print("ERR: " + (e && e.stack ? e.stack : e)); throw e; }});
"""
        cp = subprocess.run([str(jsc_bin), "-e", harness], capture_output=True, text=True, timeout=15)
        self.assertEqual(cp.returncode, 0, f"JSC v0.2.20 wizard harness failed: {cp.stdout}\n{cp.stderr}")
        self.assertIn("JSC_V0220_DUAL_MODE_WIZARD_OK", cp.stdout)

    def test_29_official_browser_app_icons_engine_labels_and_bilingual_i18n(self) -> None:
        """Verify /api/browser_icon/<id>, Chromium/Gecko engine labels, zh/non-zh auto language, and manual toggle."""
        import re
        import xml.etree.ElementTree as ET

        png_64 = b"\x89PNG\r\n\x1a\n" + b"64x64_PAYLOAD_END\x00"
        png_128 = b"\x89PNG\r\n\x1a\n" + b"128x128_RETINA_PAYLOAD_END\x00"
        c1 = b"ic12" + struct.pack(">I", 8 + len(png_64)) + png_64
        c2 = b"ic07" + struct.pack(">I", 8 + len(png_128)) + png_128
        icns_blob = b"icns" + struct.pack(">I", 8 + len(c1) + len(c2)) + c1 + c2
        self.assertEqual(mod._extract_png_from_icns_bytes(icns_blob), png_128)

        self.assertGreaterEqual(len(mod.FALLBACK_BROWSER_ICON_SVGS), 22)
        for bid, svg_txt in mod.FALLBACK_BROWSER_ICON_SVGS.items():
            root = ET.fromstring(svg_txt)
            self.assertEqual(root.attrib.get("viewBox"), "0 0 64 64", f"Bad viewBox on {bid}")
            self.assertNotIn("gradient", svg_txt.lower(), f"Forbidden gradient in {bid}")

        httpd, _csrf_tok = mod.create_gui_http_server(
            arc_path=str(self.arc_root), zen_path=str(self.zen_root), port=0
        )
        port = httpd.server_address[1]
        t = threading.Thread(target=httpd.serve_forever, daemon=True)
        t.start()
        try:
            base = f"http://127.0.0.1:{port}"
            for bid in ("arc", "zen", "helium", "ego-lite", "firefox", "__bundle__", "custom-test-xyz"):
                with urllib.request.urlopen(f"{base}/api/browser_icon/{bid}?v=2", timeout=10) as resp:
                    self.assertEqual(resp.status, 200)
                    ctype = resp.headers.get("Content-Type", "")
                    etag_hdr = resp.headers.get("ETag", "")
                    raw_icon = resp.read()
                    self.assertIn("no-cache", resp.headers.get("Cache-Control", ""))
                    self.assertTrue(etag_hdr.startswith('"') and etag_hdr.endswith('"'))
                    if "image/png" in ctype:
                        self.assertTrue(raw_icon.startswith(b"\x89PNG\r\n\x1a\n"))
                        if bid == "zen" and sys.platform == "darwin" and Path("/Applications/Zen.app").is_dir():
                            self.assertGreater(len(raw_icon), 18000, "Zen.app must render real Assets.car/NSWorkspace icon, not legacy 11KB firefox.icns")
                    else:
                        self.assertIn("image/svg+xml", ctype)
                        self.assertIn(b"<svg", raw_icon)
                inm_req = urllib.request.Request(f"{base}/api/browser_icon/{bid}?v=2", headers={"If-None-Match": etag_hdr})
                with self.assertRaises(urllib.error.HTTPError) as ctx304:
                    urllib.request.urlopen(inm_req, timeout=5)
                self.assertEqual(ctx304.exception.code, 304)
            head_req = urllib.request.Request(f"{base}/api/browser_icon/helium", method="HEAD")
            with urllib.request.urlopen(head_req, timeout=5) as hresp:
                self.assertEqual(hresp.status, 200)
                self.assertEqual(hresp.read(), b"")
                self.assertGreater(int(hresp.headers.get("Content-Length", "0")), 100)
            with self.assertRaises(urllib.error.HTTPError) as ctx404:
                urllib.request.urlopen(f"{base}/api/browser_icon/", timeout=5)
            self.assertEqual(ctx404.exception.code, 404)
            with urllib.request.urlopen(f"{base}/", timeout=5) as idx_resp:
                rendered = idx_resp.read().decode("utf-8")
        finally:
            httpd.shutdown()
            httpd.server_close()

        self.assertNotIn("Firefox 系列", rendered)
        self.assertNotIn("Chromium 系列", rendered)
        self.assertIn("Chromium 内核", rendered)
        self.assertIn("Gecko 内核", rendered)
        self.assertIn('L("Chromium 内核", "Chromium")', rendered)
        self.assertIn('L("Gecko 内核", "Gecko")', rendered)
        self.assertNotIn("Chromium Engine", rendered)
        self.assertNotIn("Gecko Engine", rendered)
        self.assertNotIn('<circle cx="13" cy="8" r="1.5"/>', rendered)
        self.assertIn('<path d="M2 4.6l1.5 1.5 2.8-2.9M9 4.6h5M2 11.4l1.5 1.5 2.8-2.9M9 11.4h5"/>', rendered)
        self.assertIn(".wiz-select-row select:not(:disabled)", rendered)
        self.assertIn(".wiz-chip-wrap .prof-chip.is-checked", rendered)
        self.assertIn(".wiz-pill.is-accent { background: var(--tag-auth-bg); border-color: var(--tag-auth-border); color: var(--ink);", rendered)
        self.assertNotIn(".wiz-pill.is-accent { background: var(--ink);", rendered)
        self.assertNotIn(".wiz-chip-btn.is-active { background: var(--ink);", rendered)
        self.assertIn('[data-theme="dark"] select {', rendered)

        jsc_bin = Path("/System/Library/Frameworks/JavaScriptCore.framework/Versions/Current/Helpers/jsc")
        if not jsc_bin.is_file():
            return
        scripts = re.findall(r"<script\b[^>]*>(.*?)</script>", rendered, flags=re.S | re.I)
        main_js = scripts[-1]
        id_tags = re.findall(r"<([a-zA-Z0-9]+)\b[^>]*\bid=\"([^\"]+)\"[^>]*>", rendered)
        harness = f"""
const __ID_TAGS__ = {json.dumps(id_tags)};
const __MAIN_JS__ = {json.dumps(main_js)};
function makeStorage() {{
  const m = Object.create(null);
  return {{
    getItem: function(k) {{ return Object.prototype.hasOwnProperty.call(m, k) ? m[k] : null; }},
    setItem: function(k, v) {{ m[String(k)] = String(v); }},
    removeItem: function(k) {{ delete m[String(k)]; }}
  }};
}}
function bootLangHarness(localStore, navObj, searchQs) {{
  const byId = Object.create(null), reqs = [];
  function makeCl() {{
    const s = new Set();
    return {{
      add: function() {{ for (let i = 0; i < arguments.length; i++) s.add(String(arguments[i])); }},
      remove: function() {{ for (let i = 0; i < arguments.length; i++) s.delete(String(arguments[i])); }},
      toggle: function(c, f) {{ const n = f === undefined ? !s.has(c) : Boolean(f); if (n) s.add(c); else s.delete(c); return n; }},
      contains: function(c) {{ return s.has(c); }},
      _reset: function(v) {{ s.clear(); String(v || "").split(/\\s+/).filter(Boolean).forEach(function(x) {{ s.add(x); }}); }}
    }};
  }}
  function makeEl(tag, id) {{
    const ls = Object.create(null), at = Object.create(null), cl = makeCl();
    const el = {{
      tagName: String(tag || "DIV").toUpperCase(), id: id || "", hidden: false, disabled: false,
      checked: id !== "includeTabs" && id !== "wizCatTabsCheck", indeterminate: false, textContent: "", title: "", src: "", label: "",
      dataset: Object.create(null), style: Object.create(null), children: [], classList: cl, _html: "", _val: "",
      set className(v) {{ cl._reset(v); }}, get className() {{ return ""; }},
      set innerHTML(v) {{
        this._html = String(v == null ? "" : v); this.children = [];
        const cbM = /class="profCheck"\\s+value="([^"]*)"/.exec(this._html);
        if (cbM) {{ const c = makeEl("INPUT", ""); c._val = cbM[1]; c.checked = /\\bchecked\\b/.test(this._html); this._profCb = c; this.children.push(c); }}
      }},
      get innerHTML() {{ return this._html; }},
      appendChild: function(c) {{ this.children.push(c); return c; }}, remove: function() {{}},
      focus: function() {{}}, blur: function() {{}}, scrollIntoView: function() {{}},
      setAttribute: function(k, v) {{ at[k] = String(v); }}, getAttribute: function(k) {{ return at[k] || null; }},
      addEventListener: function(t, f) {{ (ls[t] = ls[t] || []).push(f); }},
      dispatchEvent: function(ev) {{ const e = ev || {{}}; if (!e.target) e.target = this; e.preventDefault = function(){{}}; e.stopPropagation = function(){{}}; (ls[e.type] || []).forEach(function(fn) {{ fn.call(el, e); }}); }},
      click: function() {{ this.dispatchEvent({{ type: "click", target: this }}); }},
      querySelector: function() {{ return this._profCb || null; }}, closest: function() {{ return null; }},
      get options() {{
        if (this.tagName !== "SELECT") return undefined;
        const out = [];
        this.children.forEach(function(c) {{ if (c.tagName === "OPTGROUP") (c.children || []).forEach(function(o) {{ out.push(o); }}); else out.push(c); }});
        return out;
      }},
      get selectedIndex() {{ return 0; }},
      get value() {{ const opts = this.options; return (opts && opts.length) ? (this._val || opts[0].value) : this._val; }},
      set value(v) {{ this._val = String(v == null ? "" : v); }}
    }};
    if (id) byId[id] = el;
    return el;
  }}
  __ID_TAGS__.forEach(function(p) {{
    const e = makeEl(p[0], p[1]);
    if (p[1] === "conflictPolicy") e._val = "overwrite";
    if (p[1] === "siteSort" || p[1] === "extSort") e._val = "recommended";
  }});
  const docEl = makeEl("HTML", "");
  const document = {{
    title: "", documentElement: docEl, body: makeEl("BODY", ""), activeElement: makeEl("BODY", ""),
    createElement: function(t) {{ return makeEl(t, ""); }},
    getElementById: function(id) {{ if (!byId[id]) throw new Error("Missing #" + id); return byId[id]; }},
    querySelectorAll: function(sel) {{
      if (sel.indexOf(".profCheck") >= 0) return (byId["profilesStrip"].children || []).map(function(c) {{ return c._profCb; }}).filter(function(c) {{ return c && (sel === ".profCheck" || c.checked); }});
      return [];
    }}, addEventListener: function() {{}}
  }};
  function fetch(url, opts) {{
    const body = (opts && opts.body) ? JSON.parse(opts.body) : {{}};
    return new Promise(function(res) {{ reqs.push({{ url: url, body: body, resolve: function(obj) {{ res({{ ok: true, status: 200, text: function() {{ return Promise.resolve(JSON.stringify(obj)); }} }}); }} }}); }});
  }}
  const win = {{
    innerWidth: 1440, innerHeight: 900, location: {{ search: searchQs || "", pathname: "/", hash: "" }},
    history: {{ replaceState: function() {{}} }}, confirm: function() {{ return true; }}, prompt: function() {{ return null; }}, open: function() {{}}
  }};
  const fn = new Function("window","document","localStorage","sessionStorage","navigator","fetch","setTimeout","clearTimeout","URL","Blob","FileReader","TextDecoder",
    __MAIN_JS__ + "\\nreturn {{ getLang: function(){{ return activeUiLang; }} }};");
  const api = fn(win, document, localStore, makeStorage(), navObj, fetch, function(){{ return 1; }}, function(){{}}, {{ createObjectURL: function(){{ return "blob:1"; }}, revokeObjectURL: function(){{}} }}, function(){{}}, function(){{}}, function(){{}});
  return {{ byId: byId, docEl: docEl, reqs: reqs, api: api }};
}}
function assert(c, m) {{ if (!c) throw new Error("I18N29_FAIL: " + m); }}
async function tick() {{ for (let i = 0; i < 8; i++) await Promise.resolve(); }}
(async function() {{
  const bList = [{{ id: "arc", name: "Arc", engine: "chromium" }}, {{ id: "zen", name: "Zen Browser", engine: "gecko" }}];
  const scanPayload = {{ viewer_browser_id: "zen", source_browsers: bList, target_browsers: bList, selected_source_id: "arc", selected_source_name: "Arc", selected_target_id: "zen", selected_target_name: "Zen Browser", selected_zen_path: "/z/d", zen_running: false, zen_profiles: [{{ name: "Default", path: "/z/d", schema_version: 16, running: true }}], rows: [{{ dir_name: "Default", display_name: "Personal", spaces: [], total_rows: 10, encrypted_rows: 10, ls_origins_count: 1, ls_keys_count: 2, open_tabs_count: 3, pinned_tabs_count: 1, user_context_id: 0, container_name: "Default", match_reason: "主配置默认映射 (与 Zen 1.24b+ ArcProfileMigrator 一致)", needs_creation: true }}] }};

  // 1. Chinese locale (zh-TW) -> zh (closed selector shows active language "简体中文", menu hidden)
  const hZh = bootLangHarness(makeStorage(), {{ language: "zh-TW", languages: ["zh-TW", "en-US"] }}, "");
  assert(hZh.api.getLang() === "zh" && hZh.byId["langToggleLabel"].textContent === "简体中文", "zh-TW auto-selected zh with 简体中文 current label");
  assert(hZh.byId["langDropdownMenu"].hidden === true && hZh.byId["langOptZh"].getAttribute("aria-checked") === "true", "zh menu closed & zh option checked");

  // 2. Non-Chinese locale (ja-JP) -> en automatically (closed selector shows "English", zero Chinese characters on trigger!)
  const store = makeStorage();
  const hEn = bootLangHarness(store, {{ language: "ja-JP", languages: ["ja-JP"] }}, "");
  assert(hEn.api.getLang() === "en" && hEn.byId["langToggleLabel"].textContent === "English", "non-Chinese locale ja-JP auto-selected en with English current label");
  assert(hEn.byId["langToggleBtn"].getAttribute("title") === "Language: English" && hEn.byId["langDropdownMenu"].hidden === true, "English tooltip & closed dropdown");
  assert(!hEn.byId["refreshBtn"].classList.contains("is-loading") && hEn.byId["refreshBtnLabel"].textContent === "Refresh" && !hEn.byId["wizLoadingBar"].hidden, "English boot passive read shows Refresh button idle while wizLoadingBar reads");
  assert(hEn.docEl.getAttribute("lang") === "en" && hEn.docEl.getAttribute("data-lang") === "en", "html lang=en set");
  const bootEnScan = hEn.reqs.shift();
  assert(bootEnScan.url === "/api/scan" && bootEnScan.body.lightweight === true, "English Wizard Step 1 boot requests lightweight /api/scan");
  bootEnScan.resolve(scanPayload);
  await tick();
  assert(hEn.reqs.length === 0, "English Wizard Step 1 boot makes zero eager /api/sites or /api/extensions calls");
  assert(hEn.byId["geekSourceIcon"].getAttribute("src") === "/api/browser_icon/arc?v=2" && hEn.byId["geekTargetIcon"].getAttribute("src") === "/api/browser_icon/zen?v=2", "Geek route icons synced");
  assert(hEn.byId["wizSourceBrowserList"].innerHTML.indexOf('/api/browser_icon/arc?v=2') !== -1 && hEn.byId["wizSourceBrowserList"].innerHTML.indexOf('<span class="wiz-bsub">Chromium') !== -1 && hEn.byId["wizSourceBrowserList"].innerHTML.indexOf("Chromium Engine") === -1, "Wizard cards render official app icons & Chromium without Engine");
  assert(hEn.byId["wizTargetBrowserList"].innerHTML.indexOf('/api/browser_icon/zen?v=2') !== -1 && hEn.byId["wizTargetBrowserList"].innerHTML.indexOf('<span class="wiz-bsub">Gecko') !== -1 && hEn.byId["wizTargetBrowserList"].innerHTML.indexOf("Gecko Engine") === -1, "Wizard target renders Gecko without Engine");
  const gLabelsEn = hEn.byId["sourceBrowser"].children.map(function(g) {{ return g.label; }});
  assert(gLabelsEn[0] === "Chromium" && gLabelsEn[1] === "Gecko", "Geek optgroup labels in English omit Engine");

  // 3. Dropdown menu open & manual switch en -> zh -> en + localStorage persistence + ?lang= override
  hEn.byId["langToggleBtn"].click();
  assert(!hEn.byId["langDropdownMenu"].hidden && hEn.byId["langToggleBtn"].getAttribute("aria-expanded") === "true", "clicking langToggleBtn opens dropdown menu");
  hEn.byId["langOptZh"].click();
  assert(hEn.byId["langDropdownMenu"].hidden && hEn.api.getLang() === "zh" && store.getItem("bs_ui_lang_v1") === "zh" && hEn.byId["langToggleLabel"].textContent === "简体中文", "dropdown selected 简体中文 and closed menu");
  const gLabelsZh = hEn.byId["sourceBrowser"].children.map(function(g) {{ return g.label; }});
  assert(gLabelsZh[0] === "Chromium 内核" && gLabelsZh[1] === "Gecko 内核", "Geek optgroup labels live-switched to Chromium 内核 / Gecko 内核");
  assert(hEn.byId["wizSourceBrowserList"].innerHTML.indexOf("Chromium 内核") !== -1 && hEn.byId["wizSourceBrowserList"].innerHTML.indexOf("Gecko 内核") !== -1, "Wizard cards live-switched to Chromium 内核 / Gecko 内核");
  hEn.byId["langToggleBtn"].click();
  hEn.byId["langOptEn"].click();
  assert(hEn.byId["langDropdownMenu"].hidden && hEn.api.getLang() === "en" && store.getItem("bs_ui_lang_v1") === "en" && hEn.byId["langToggleLabel"].textContent === "English", "dropdown selected English and closed menu");
  const hSaved = bootLangHarness(store, {{ language: "zh-CN", languages: ["zh-CN"] }}, "");
  assert(hSaved.api.getLang() === "en", "saved manual choice persisted across reload");
  const hUrl = bootLangHarness(store, {{ language: "en-US", languages: ["en-US"] }}, "?lang=zh");
  assert(hUrl.api.getLang() === "zh", "?lang=zh URL override honored");
  print("JSC_V0220_ICONS_ENGINES_I18N_OK");
}})().catch(function(e) {{ print("ERR: " + (e && e.message ? e.message : e) + "\\n" + (e && e.stack ? e.stack : "")); throw e; }});
"""
        cp29 = subprocess.run([str(jsc_bin), "-e", harness], capture_output=True, text=True, timeout=15)
        self.assertEqual(cp29.returncode, 0, f"JSC v0.2.20 icons/i18n harness failed: {cp29.stdout}\n{cp29.stderr}")
        self.assertIn("JSC_V0220_ICONS_ENGINES_I18N_OK", cp29.stdout)

    def test_30_multichannel_firefox_beta_dev_nightly_and_installed_app_discovery(self) -> None:
        """Verify Firefox Stable/Beta/Dev/Nightly & multi-channel Chromium app discovery + compatibility.ini profile attribution."""
        import os
        import unittest.mock

        self.assertEqual(mod._identify_browser_id_from_exec_or_app("/Applications/Firefox.app/Contents/MacOS/firefox"), "firefox")
        self.assertEqual(mod._identify_browser_id_from_exec_or_app("/Applications/Firefox Beta.app/Contents/MacOS/firefox"), "firefox-beta")
        self.assertEqual(mod._identify_browser_id_from_exec_or_app("/Applications/Firefox Developer Edition.app/Contents/MacOS/firefox"), "firefox-dev")
        self.assertEqual(mod._identify_browser_id_from_exec_or_app("/Applications/Firefox Nightly.app/Contents/MacOS/firefox"), "firefox-nightly")
        self.assertEqual(mod._identify_browser_id_from_exec_or_app("/Applications/Microsoft Edge Beta.app/Contents/MacOS/Microsoft Edge Beta"), "edge-beta")

        if sys.platform != "darwin":
            return

        fake_home = self.root / "fake_home_multichannel"
        apps_dir = fake_home / "Applications"
        for app_n in ("Firefox.app", "Firefox Beta.app", "Firefox Developer Edition.app", "Firefox Nightly.app", "Microsoft Edge Beta.app"):
            (apps_dir / app_n / "Contents" / "MacOS").mkdir(parents=True, exist_ok=True)

        ff_base = fake_home / "Library" / "Application Support" / "Firefox"
        prof_specs = [
            ("Profile0", "default-release", "Profiles/r1.default-release", "Firefox.app"),
            ("Profile1", "default-beta", "Profiles/b1.default-beta", "Firefox Beta.app"),
            ("Profile2", "dev-edition-default", "Profiles/d1.dev-edition-default", "Firefox Developer Edition.app"),
            ("Profile3", "default-nightly", "Profiles/n1.default-nightly", "Firefox Nightly.app"),
        ]
        ini_lines = []
        for sec, pname, rel_p, app_n in prof_specs:
            pdir = ff_base / rel_p
            pdir.mkdir(parents=True, exist_ok=True)
            (pdir / "prefs.js").write_text("", encoding="utf-8")
            (pdir / "compatibility.ini").write_text(
                f"[Compatibility]\nLastPlatformDir={apps_dir / app_n}/Contents/Resources\n",
                encoding="utf-8",
            )
            ini_lines.append(f"[{sec}]\nName={pname}\nIsRelative=1\nPath={rel_p}\nDefault={'1' if sec == 'Profile0' else '0'}\n")
        (ff_base / "profiles.ini").write_text("\n".join(ini_lines), encoding="utf-8")

        with unittest.mock.patch.dict(os.environ, {"HOME": str(fake_home)}), \
             unittest.mock.patch.object(mod, "_snapshot_running_browser_ids", return_value=set()), \
             unittest.mock.patch.object(mod, "_detect_system_default_browser_id", return_value="firefox"):
            mod.clear_runtime_caches(running_only=False)
            eps = mod.discover_all_browser_endpoints()
            ep_ids = {e["id"] for e in eps}
            self.assertEqual(ep_ids, {"firefox", "firefox-beta", "firefox-dev", "firefox-nightly", "edge-beta"})

            for bid, expected_dir in (
                ("firefox", "r1.default-release"),
                ("firefox-beta", "b1.default-beta"),
                ("firefox-dev", "d1.dev-edition-default"),
                ("firefox-nightly", "n1.default-nightly"),
            ):
                ep = mod.resolve_any_endpoint(bid, include_storage_counts=False)
                sel = mod.select_zen_profile(ep.gecko_profiles, None)
                self.assertEqual(sel.path.name, expected_dir, f"{bid} did not auto-select {expected_dir}")

            srv, tok = mod.create_gui_http_server(port=0)
            th = threading.Thread(target=srv.serve_forever, daemon=True)
            th.start()
            try:
                u = f"http://127.0.0.1:{srv.server_address[1]}"
                req = urllib.request.Request(
                    u + "/api/scan",
                    data=json.dumps({"source_browser": "firefox-nightly", "target_browser": "edge-beta"}).encode("utf-8"),
                    headers={"Content-Type": "application/json", "X-C2F-Token": tok},
                    method="POST",
                )
                sc = json.loads(urllib.request.urlopen(req, timeout=5).read().decode("utf-8"))
                self.assertEqual(sc["selected_source_id"], "firefox-nightly")
                self.assertEqual(sc["selected_target_id"], "edge-beta")
                self.assertEqual(sc["zen_profiles"], [])
                self.assertIn("Microsoft Edge Beta", sc["access_warning"])
            finally:
                srv.shutdown()
                srv.server_close()

    def test_31_multikeychain_stale_entry_fallback_h3yun_auth_and_ui_symmetry(self) -> None:
        """Verify multi-Keychain stale-entry fallback (source + empty-target sibling calibration), H3Yun auth signals, v24 xsite=1, and From/To pill symmetry."""
        import sqlite3
        import tempfile
        import time
        import unittest.mock
        import browser_sessions as mod

        # 1. H3Yun & DingTalk enterprise SaaS auth-signal recognition
        self.assertTrue(mod.is_likely_auth_cookie_name("h3_token"))
        self.assertTrue(mod.is_likely_auth_cookie_name("h3_EngineCode"))
        self.assertTrue(mod.is_likely_auth_cookie_name("ASP.NET_SessionId", is_httponly=1))
        self.assertTrue(mod.is_likely_auth_local_storage_key("h3_loginInfo"))
        self.assertTrue(mod.is_likely_auth_local_storage_key("dingdoc-portal-biz:USER_INFO"))

        # 2. Tabbit spec orders ("Tabbit Safe Storage", "Tabbit") first and keeps legacy fallback
        tabbit_spec = mod.CHROMIUM_SPECS_BY_ID["tabbit"]
        self.assertEqual(tabbit_spec.keychain_services[0], ("Tabbit Safe Storage", "Tabbit"))
        self.assertIn(("Tabbit Browser Safe Storage", "Tabbit Browser"), tabbit_spec.keychain_services)

        # 3. UI Route Banner From / To symmetric .wiz-pill text color, clean · Profile breadcrumb & Neutral-Surface Completion UI
        tpl = mod.GUI_TEMPLATE
        self.assertIn('<span class="wiz-pill">搬出</span>', tpl)
        self.assertIn('<span class="wiz-pill">搬入</span>', tpl)
        self.assertNotIn('<span class="wiz-pill is-accent">搬入</span>', tpl)
        self.assertIn('.field-label { color: var(--ink-muted); font-size: 11.5px; font-weight: 500;', tpl)
        self.assertIn('· Profile: ', tpl)
        self.assertIn('.notice-bar.is-ok { background: var(--surface); border-color: var(--border-strong); border-left: 3px solid var(--dot-ok); color: var(--ink); }', tpl)
        self.assertIn('.wiz-step-tab.is-done:not(.is-active) { border-color: var(--border); background: var(--surface); color: var(--ink); }', tpl)
        self.assertIn('border: 1px solid var(--border); background: var(--bg); color: var(--ink);', tpl)
        self.assertNotIn('border: 1px solid var(--ok-border); background: var(--ok-bg); color: var(--ok-ink);', tpl)

        # 4. Multi-Keychain orphaned/stale entry fallback on BOTH Source decryption and empty-Profile Target encryption
        with tempfile.TemporaryDirectory() as td_raw:
            td = Path(td_raw)
            src_root = td / "SrcTabbit"
            src_def = src_root / "Default"
            src_def.mkdir(parents=True)
            (src_def / "Preferences").write_text('{"profile":{"name":"Main"}}', encoding="utf-8")

            tgt_root = td / "TgtEgo"
            tgt_def = tgt_root / "Default"
            tgt_p2 = tgt_root / "Profile 2"
            tgt_def.mkdir(parents=True)
            tgt_p2.mkdir(parents=True)
            (tgt_def / "Preferences").write_text('{"profile":{"name":"Personal"}}', encoding="utf-8")
            (tgt_p2 / "Preferences").write_text('{"profile":{"name":"Work"}}', encoding="utf-8")

            # Source cookies encrypted with active second candidate ("active-tabbit-pw"), NOT stale first ("stale-old-tabbit-pw")
            active_src_vault = mod.EphemeralArcKeyVault(src_root, explicit_passphrase="active-tabbit-pw")
            s_conn = sqlite3.connect(str(src_def / "Cookies"))
            mod._ensure_chromium_cookies_initialized(s_conn)
            now_chr = int((time.time() + 11644473600) * 1_000_000)
            exp_chr = now_chr + 36 * 3600 * 1_000_000
            for nm, val, is_pers, exp_v, ss_v in (
                ("h3_token", "jwt_bearer_payload_2kb", 1, exp_chr, -1),
                ("h3_EngineCode", "cf92isrpcu8a9a993ee5hdzn1", 1, exp_chr, -1),
                ("ASP.NET_SessionId", "aspnet_live_sid_24chars0", 0, 0, 1),
            ):
                ev = mod.encrypt_chromium_cookie_value(active_src_vault, "www.h3yun.com", val, db_version=24)
                s_conn.execute(
                    "INSERT INTO cookies (creation_utc, host_key, top_frame_site_key, name, value, encrypted_value, path, expires_utc, "
                    "is_secure, is_httponly, last_access_utc, has_expires, is_persistent, priority, samesite, source_scheme, source_port, "
                    "last_update_utc, source_type, has_cross_site_ancestor) VALUES (?, 'www.h3yun.com', '', ?, '', ?, '/', ?, 0, 1, ?, ?, ?, 1, ?, 2, 443, ?, 1, 1)",
                    (now_chr - 999999999 + len(nm), nm, ev, exp_v, now_chr, is_pers, is_pers, ss_v, now_chr),
                )
            s_conn.commit()
            s_conn.close()
            active_src_vault.forget()

            # Target Profile 2 Cookies is EMPTY (brand-new profile), while sibling Default/Cookies has 1 row encrypted with "active-ego-pw"
            active_tgt_vault = mod.EphemeralArcKeyVault(tgt_root, explicit_passphrase="active-ego-pw")
            td_conn = sqlite3.connect(str(tgt_def / "Cookies"))
            mod._ensure_chromium_cookies_initialized(td_conn)
            td_ev = mod.encrypt_chromium_cookie_value(active_tgt_vault, ".aliyun.com", "cna_seed", db_version=24)
            td_conn.execute(
                "INSERT INTO cookies (creation_utc, host_key, top_frame_site_key, name, value, encrypted_value, path, expires_utc, "
                "is_secure, is_httponly, last_access_utc, has_expires, is_persistent, priority, samesite, source_scheme, source_port, "
                "last_update_utc, source_type, has_cross_site_ancestor) VALUES (?, '.aliyun.com', '', 'cna', '', ?, '/', ?, 1, 0, ?, 1, 1, 1, 0, 2, 443, ?, 2, 1)",
                (now_chr, td_ev, exp_chr, now_chr, now_chr),
            )
            td_conn.commit()
            td_conn.close()

            # Simulate multi-secret macOS Keychain returning [STALE_FIRST, ACTIVE_SECOND] on both source & target vaults!
            def _make_multi_vault(ud_path, stale_pw, real_pw):
                v = mod.EphemeralArcKeyVault(ud_path)
                k_stale = mod.hashlib.pbkdf2_hmac("sha1", stale_pw.encode("utf-8"), mod.CHROME_PBKDF2_SALT, mod.CHROME_PBKDF2_ITERATIONS_MACOS, dklen=mod.CHROME_AES128_KEY_LEN)
                k_real = mod.hashlib.pbkdf2_hmac("sha1", real_pw.encode("utf-8"), mod.CHROME_PBKDF2_SALT, mod.CHROME_PBKDF2_ITERATIONS_MACOS, dklen=mod.CHROME_AES128_KEY_LEN)
                v._mac_cbc_keys = [bytearray(k_stale), bytearray(k_real)]
                v._mac_cbc_key = v._mac_cbc_keys[0]
                v._unlocked = True
                return v

            src_profs = mod.resolve_any_endpoint(str(src_root), include_storage_counts=False).chromium_profiles
            tgt_profs = mod.resolve_any_endpoint(str(tgt_root), include_storage_counts=False).chromium_profiles
            tgt_p2_info = next(p for p in tgt_profs if p.dir_name == "Profile 2")
            dmap = mod.ProfileMapping("Default", "Main", [], 0, "Work", "test")

            with _make_multi_vault(src_root, "stale-old-tabbit-pw", "active-tabbit-pw") as sv:
                cks, st = mod.read_and_convert_arc_profile_cookies(
                    src_profs[0], dmap, sv, now_us=int(time.time() * 1_000_000), include_session=True
                )
            self.assertEqual(st.decrypt_failed, 0)
            self.assertEqual(len(cks), 3)
            self.assertEqual({c.name: c.value for c in cks}, {
                "h3_token": "jwt_bearer_payload_2kb",
                "h3_EngineCode": "cf92isrpcu8a9a993ee5hdzn1",
                "ASP.NET_SessionId": "aspnet_live_sid_24chars0",
            })

            with _make_multi_vault(tgt_root, "stale-old-ego-pw", "active-ego-pw") as tv:
                mod.apply_cookies_to_chromium(tgt_p2_info, [(cks, st)], tv, conflict_policy="overwrite", dry_run=False)

            # Verify written cookies in Profile 2 decrypt cleanly with active-ego-pw AND have has_cross_site_ancestor == 1!
            chk_conn = sqlite3.connect(str(tgt_p2_info.cookies_db_path))
            written_rows = chk_conn.execute(
                "SELECT host_key, name, value, encrypted_value, has_cross_site_ancestor, source_scheme, samesite FROM cookies ORDER BY name"
            ).fetchall()
            chk_conn.close()
            self.assertEqual(len(written_rows), 3)
            decrypted_back = {}
            for hk, nm, pv, ev, xsite, sch, ss in written_rows:
                self.assertEqual(xsite, 1, f"Unpartitioned cookie {nm} must have has_cross_site_ancestor=1")
                self.assertEqual(sch, 2, f"HTTPS cookie {nm} with is_secure=0 must preserve source_scheme=2")
                decrypted_back[nm] = active_tgt_vault.decrypt_cookie(hk, pv, bytes(ev), 24)
            active_tgt_vault.forget()
            self.assertEqual(decrypted_back["h3_token"], "jwt_bearer_payload_2kb")
            self.assertEqual(decrypted_back["h3_EngineCode"], "cf92isrpcu8a9a993ee5hdzn1")
            self.assertEqual(decrypted_back["ASP.NET_SessionId"], "aspnet_live_sid_24chars0")

    def test_32_lazy_keychain_stepping_custom_spec_isolation_and_uninstalled_app_filter(self) -> None:
        """Verify custom directories never probe uninstalled browsers' Keychains, lazy stepping avoids extra prompts, and uninstalled macOS apps are filtered."""
        import os
        import subprocess
        import unittest.mock

        # 1. Unknown/custom directory spec MUST NOT include orphaned uninstalled browser Keychains (Helium, Vivaldi, etc.)
        custom_dir = self.root / "UnknownCustomChromiumDir"
        custom_dir.mkdir(parents=True)
        inferred = mod.infer_chromium_browser_spec(custom_dir)
        self.assertEqual(inferred.browser_id, "custom")
        svc_names = {svc for svc, _ in inferred.keychain_services}
        self.assertNotIn("Helium Storage Key", svc_names)
        self.assertNotIn("Vivaldi Safe Storage", svc_names)
        self.assertEqual(inferred.keychain_services, (("Chromium Safe Storage", "Chromium"), ("Chrome Safe Storage", "Chrome")))

        # 2. Lazy Keychain candidate stepping on darwin: stops at candidate #1 if valid; steps to #2 if #1 fails, NEVER touches #3!
        seed_vault = mod.EphemeralArcKeyVault(custom_dir, explicit_passphrase="real-second-secret")
        ev_sample = mod.encrypt_chromium_cookie_value(seed_vault, "www.h3yun.com", "token_ok", db_version=24)
        seed_vault.forget()

        queried_cmds = []

        def _fake_security(_vself, cmd):
            queried_cmds.append(tuple(cmd))
            if "PrimarySvc" in cmd and "-a" in cmd:
                return subprocess.CompletedProcess(cmd, 0, "stale-first-secret\n", "")
            if "SecondarySvc" in cmd and "-a" in cmd:
                return subprocess.CompletedProcess(cmd, 0, "real-second-secret\n", "")
            if "Chrome Safe Storage" in cmd:
                return subprocess.CompletedProcess(cmd, 0, "unrelated-chrome-secret\n", "")
            return subprocess.CompletedProcess(cmd, 44, "", "could not be found")

        with unittest.mock.patch.object(mod.sys, "platform", "darwin"), \
             unittest.mock.patch.object(mod.EphemeralArcKeyVault, "_exec_macos_security_cmd", _fake_security):
            v_lazy = mod.EphemeralArcKeyVault(
                custom_dir,
                keychain_service="PrimarySvc",
                keychain_account="PrimaryAcc",
                keychain_candidates=(
                    ("PrimarySvc", "PrimaryAcc"),
                    ("SecondarySvc", "SecondaryAcc"),
                    ("Chrome Safe Storage", "Chrome"),
                ),
            )
            v_lazy.unlock()
            # Only candidate #1 was queried on unlock()!
            self.assertEqual(len(queried_cmds), 1)
            self.assertIn("PrimarySvc", queried_cmds[0])

            # Decrypting ev_sample fails with PrimarySvc -> lazily fetches SecondarySvc -> succeeds WITHOUT touching Chrome Safe Storage!
            pt_val = v_lazy.decrypt_cookie("www.h3yun.com", "", ev_sample, 24)
            self.assertEqual(pt_val, "token_ok")
            all_queried_flat = " ".join(" ".join(c) for c in queried_cmds)
            self.assertIn("SecondarySvc", all_queried_flat)
            self.assertNotIn("Chrome Safe Storage", all_queried_flat)
            v_lazy.forget()

        # 3. Uninstalled macOS browsers (leftover Application Support folder, no .app bundle) are excluded when _is_real_os_user_home() is True
        fake_home = self.root / "real_home_sim"
        for rel_d in ("Library/Application Support/net.imput.helium/Default", "Library/Application Support/Vivaldi/Default", "Library/Application Support/Tabbit/Default"):
            d_p = fake_home / rel_d
            d_p.mkdir(parents=True)
            (d_p / "Cookies").write_bytes(b"SQLite format 3\x00")

        def _fake_launch_target(engine, bid):
            if engine == "chromium" and bid == "tabbit":
                return Path("/Applications/Tabbit.app")
            return None

        with unittest.mock.patch.dict(os.environ, {"HOME": str(fake_home)}), \
             unittest.mock.patch.object(mod.sys, "platform", "darwin"), \
             unittest.mock.patch.object(mod, "_is_real_os_user_home", return_value=True), \
             unittest.mock.patch.object(mod, "resolve_browser_launch_target", side_effect=_fake_launch_target):
            mod.clear_runtime_caches(running_only=False)
            found_ids = [s.browser_id for s, _ in mod.discover_installed_chromium_browsers()]
            self.assertEqual(found_ids, ["tabbit"])
            self.assertNotIn("helium", found_ids)
            self.assertNotIn("vivaldi", found_ids)

        # 4. Backend /api/scan lightweight=True skips heavy storage/tab parsing and sets counts_deferred=True
        import threading
        import urllib.request
        httpd, csrf_tok = mod.create_gui_http_server(str(self.arc_root), str(self.zen_root), 0)
        port = httpd.server_address[1]
        t_srv = threading.Thread(target=httpd.serve_forever, daemon=True)
        t_srv.start()
        try:
            def _post_api(ep_path: str, payload: dict) -> dict:
                req_o = urllib.request.Request(
                    f"http://127.0.0.1:{port}{ep_path}",
                    data=json.dumps(payload).encode("utf-8"),
                    headers={"Content-Type": "application/json", "X-Arc2Zen-Token": csrf_tok},
                    method="POST",
                )
                with urllib.request.urlopen(req_o, timeout=5) as resp:
                    return json.loads(resp.read().decode("utf-8"))

            with unittest.mock.patch.object(
                mod,
                "read_chromium_profile_open_tabs",
                side_effect=AssertionError("lightweight /api/scan MUST NOT parse SNSS open tabs!"),
            ):
                lw_res = _post_api("/api/scan", {"lightweight": True})
            self.assertTrue(lw_res.get("counts_deferred"))
            self.assertGreaterEqual(len(lw_res.get("rows") or []), 1)
            self.assertTrue(all(r.get("counts_deferred") is True and r.get("total_rows") == 0 for r in lw_res["rows"]))

            full_res = _post_api("/api/scan", {"lightweight": False})
            self.assertFalse(full_res.get("counts_deferred"))
            self.assertTrue(any(r.get("total_rows", 0) > 0 for r in full_res["rows"]))
        finally:
            httpd.shutdown()
            httpd.server_close()

if __name__ == "__main__":
    unittest.main(verbosity=2)
