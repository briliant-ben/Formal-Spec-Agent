import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from formal_spec_agent.lean_examples07 import verify, recheck
from test_lean_locals07 import LEAN
from test_locals07 import sample


def cases():
    initial = dict(state="S", now_ms=0, timers={}, variables=dict(n=3, buf=[7, 8]))
    after = dict(state="S", now_ms=4, timers={}, variables=dict(n=8, buf=[9]))
    event = dict(name="go", fields={"$local0": 5})
    msg = dict(message="out", fields=dict(n=8, data=[7, 8]))
    trace = [dict(rule="go", event=event, emitted=[msg], at_ms=4, after=after)]
    step = dict(kind="dispatch", event="go", at_ms=4, fields=event["fields"],
                expected=dict(status="ok", after=after, trace=trace))
    return [dict(id="capture", initial=initial, steps=[step])]


@unittest.skipUnless(LEAN, "Lean required")
class KernelExamples(unittest.TestCase):
    def test_literal_oracle_and_wrong_guard(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "kernel"
            report = verify(sample(), cases(), out)
            self.assertEqual(list(report["axioms"]), ["capture"])
            pin = report["proof_input_sha256"]
            self.assertEqual(recheck(sample(), cases(), out, Path(tmp)/"fresh", pin), report)
            with self.assertRaisesRegex(ValueError, "pin mismatch"):
                recheck(sample(), cases(), out, Path(tmp)/"other", "0" * 64)
            text = (out / "Examples.lean").read_text()
            (out / "Examples.lean").write_text(text + " -- modified")
            with self.assertRaisesRegex(ValueError, "Retained source differs"):
                recheck(sample(), cases(), out, Path(tmp)/"other", pin)
            bad = text.replace(" == true) &&", " == false) &&", 1)
            self.assertNotEqual(text, bad)
            (out / "Wrong.lean").write_text(bad)
            result = subprocess.run([LEAN, "Wrong.lean"], cwd=out, timeout=120,
                                    env=dict(PATH=os.defpath, LEAN_PATH=str(out), LANG="C.UTF-8"),
                                    text=True, capture_output=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("decide", result.stdout)
