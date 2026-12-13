import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from formal_spec_agent.capabilities import inspect_model
from formal_spec_agent.lean_timed07 import AUDIT, generate, recheck, verify
from formal_spec_agent.semantic import Session, digest
from test_lean_locals07 import LEAN

ROOT = Path(__file__).resolve().parents[1] / "examples/lean-timed07"


class TimedTests(unittest.TestCase):
    def setUp(self):
        self.model = json.loads((ROOT / "model.json").read_text())
        self.cases = json.loads((ROOT / "cases.json").read_text())

    def test_failed_batch_dependency(self):
        session = Session(self.model, self.cases)
        report = session.edit(dict(revision=digest(self.model), transition="bad",
                                   operation="replace_actions", value=[]))
        self.assertEqual(report["status"], "rejected")
        self.assertEqual(report["checked"], ["retry", "single"])
        self.assertEqual(report["counterexample"]["expected"]["fault"], "badDelay")
        self.assertEqual(session.snapshot(), self.model)

    def test_failure_alone_does_not_establish_coverage(self):
        session = Session(self.model, self.cases)
        report = session.edit(dict(revision=digest(self.model), transition="bad",
                                   operation="replace_actions", value=self.model["transitions"][-1]["actions"]))
        self.assertEqual(report["status"], "uncovered")

    def test_admission_and_bad_oracle(self):
        self.assertEqual(inspect_model(self.model)["backends"]["lean-timed07"]["status"], "needs_cases")
        row = inspect_model(self.model, self.cases)["backends"]["lean-timed07"]
        self.assertEqual(row["status"], "accepted")
        self.cases[0]["steps"][1]["expected"]["fault"] = "time"
        with self.assertRaises(ValueError):
            generate(self.model, self.cases)

    def test_unknown_failure(self):
        step = self.cases[1]["steps"][1]
        step["event"] = "absent"
        with self.assertRaises(ValueError):
            generate(self.model, self.cases)

    @unittest.skipUnless(LEAN, "Lean required")
    def test_kernel_recheck_and_negative_controls(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "kernel"
            report = verify(self.model, self.cases, out)
            self.assertEqual(set(report["theorems"]), set(AUDIT))
            self.assertEqual(list(report["axioms"]), ["retry", "single"])
            pin = report["proof_input_sha256"]
            self.assertEqual(recheck(self.model, self.cases, out, Path(tmp)/"fresh", pin), report)
            text = (out / "Examples.lean").read_text()
            for old, new in [("Outcome.error .invariant", "Outcome.error .time"),
                             ("checked program start 513", "checked program start 1")]:
                self.assertIn(old, text)
                (out / "Wrong.lean").write_text(text.replace(old, new, 1))
                result = subprocess.run([LEAN, "Wrong.lean"], cwd=out, timeout=120,
                                        env=dict(PATH=os.defpath, LEAN_PATH=str(out), LANG="C.UTF-8"),
                                        text=True, capture_output=True)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("decide", result.stdout)

    @unittest.skipUnless(LEAN, "Lean required")
    def test_rearm_cancel_and_conflict(self):
        from formal_spec_agent import ir_builder as B
        model = self.model
        rules = model["transitions"]
        expiry = next(r for r in rules if r["id"] == "expireA")
        expiry["actions"] = [
            B.act_let("old", B.var("n")),
            B.act_set("n", B.add_(B.local("old"), 1)),
            B.act_cancel_if(B.timer_on("z"), "z"),
            B.act_arm_if(B.le_(B.local("old"), 4), "a", 1)]
        rules.append(dict(rules[-1], id="overlap"))
        first = self.cases[0]
        frames = []
        for now in (5, 6, 7):
            after = dict(state="Ready", now_ms=now, timers={"a": now+1} if now < 7 else {},
                         variables=dict(n=now-1, buf=[7, 8]))
            frames.append(dict(rule="expireA", event=dict(name="expireA", fields={}), at_ms=now,
                               after=after, emitted=[]))
        conflict = dict(kind="dispatch", at_ms=7, event="bad", fields={},
                        expected=dict(status="error", fault="conflict"))
        tick = dict(kind="tick", at_ms=7, expected=dict(status="ok", trace=frames, after=after))
        case = dict(id="periodic", initial=first["initial"], steps=[first["steps"][0], conflict, tick])
        with tempfile.TemporaryDirectory() as tmp:
            report = verify(model, [case], Path(tmp) / "periodic")
            self.assertEqual(list(report["axioms"]), ["periodic"])
