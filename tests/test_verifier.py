#!/usr/bin/env python3
"""Positive and 1-byte tamper-rejection tests for kim-liu-ramsey-lean4."""
from __future__ import annotations

import json
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

import verify_all_kim_liu as verifier


class TestKimLiuVerifier(unittest.TestCase):
    def test_zero_float_ast_and_json(self) -> None:
        data = json.loads(
            (ROOT / "CERT_KIM_LIU_2026.json").read_text(encoding="utf-8"),
            parse_float=verifier.reject_json_float,
        )
        verifier.audit_zero_float_ast_and_json(data)
        verifier.audit_lean_cert_parity(data)
        verifier.verify_all_payload(data)

    def test_manifest_integrity_and_1byte_tamper_rejection(self) -> None:
        count = verifier.verify_manifest()
        self.assertGreaterEqual(count, 16)
        manifest = json.loads((ROOT / "manifest.json").read_text(encoding="utf-8"))
        # Flip 1 hex digit in first tracked SHA-256 digest
        orig = manifest["files"][0]["sha256"]
        manifest["files"][0]["sha256"] = ("0" if orig[0] != "0" else "1") + orig[1:]
        with tempfile.TemporaryDirectory() as td:
            bad_mp = Path(td) / "manifest.json"
            bad_mp.write_bytes((json.dumps(manifest, indent=2) + "\n").encode("utf-8"))
            with self.assertRaises(ValueError):
                verifier.verify_manifest(bad_mp)

    def test_60_certificate_tamper_rejections(self) -> None:
        data = json.loads(
            (ROOT / "CERT_KIM_LIU_2026.json").read_text(encoding="utf-8"),
            parse_float=verifier.reject_json_float,
        )
        rejected = verifier.run_tamper_rejection_tests(data)
        self.assertEqual(rejected, 60)


if __name__ == "__main__":
    unittest.main()
