from pathlib import Path
import shutil
import tempfile
import unittest

from formal_spec_agent.audit_build import build, recheck
from formal_spec_agent.ir_builder import validate_and_dump
from test_semantics07 import timed


@unittest.skipUnless(shutil.which("cc"), "C compiler required")
class AuditBuildTests(unittest.TestCase):
    def test_fresh_and_altered_artifacts(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            model = validate_and_dump(timed(), root / "input.json")
            out = root / "check"
            receipt = build(model, out)
            pin = receipt["receipt_sha256"]
            self.assertEqual(recheck(model, out, pin), receipt)
            with self.assertRaisesRegex(ValueError, "Invalid build receipt"):
                recheck(model, out, "0"*64)
            with self.assertRaisesRegex(ValueError, "Fresh build differs"):
                recheck(model, out, pin, fast=True)
            for name in ("audited.i", "audited.o", "audited.c", "audited.h", "fsa_lib_runtime.h"):
                artifact = out / "lib" / name
                data = artifact.read_bytes()
                artifact.write_bytes(data + b"X")
                with self.assertRaisesRegex(ValueError, "Modified build artifact"):
                    recheck(model, out, pin)
                artifact.write_bytes(data)

    def test_transitive_config_change(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            model = validate_and_dump(timed(), root / "input.json")
            cfg = root / "profile.h"
            cfg.write_text('#include "feature.h"\n')
            nested = root / "feature.h"
            nested.write_text("#define AUDITED_CHECK_INVARIANTS 1\n")
            report = build(model, root / "first", config=cfg)
            nested.write_text("#define AUDITED_CHECK_INVARIANTS 0\n")
            changed = build(model, root / "second", config=cfg)
            self.assertEqual(report["inputs"]["config"], changed["inputs"]["config"])
            self.assertNotEqual(report["inputs"]["preprocessed"], changed["inputs"]["preprocessed"])
