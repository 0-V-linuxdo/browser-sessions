#!/usr/bin/env python3
"""Zero-dependency unit & integration test suite for arc2zen_cookies.py v1.2.0 (including Visual Site Picker & HTTP API)."""

from __future__ import annotations

import ctypes
import ctypes.util
import hashlib
import importlib.util
import json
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


SCRIPT_PATH = Path(__file__).resolve().parent / "arc2zen_cookies.py"
spec = importlib.util.spec_from_file_location("arc2zen_cookies", SCRIPT_PATH)
assert spec and spec.loader
mod = importlib.util.module_from_spec(spec)
sys.modules["arc2zen_cookies"] = mod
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


if __name__ == "__main__":
    unittest.main(verbosity=2)
