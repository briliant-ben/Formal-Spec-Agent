import unittest
from unittest.mock import patch

from benchmarks.hir_packet import build, cases
from formal_spec_agent.semantic import Session, brief, digest
from test_semantic import fixture


class FeedbackTests(unittest.TestCase):
    def test_plan_matches_edit_without_execution(self):
        session = fixture()
        original = session.snapshot()
        edit = dict(revision=digest(original), transition="go", operation="replace_actions",
                    value=session.transition("go")["actions"])
        with patch("formal_spec_agent.semantic._check_case", side_effect=AssertionError):
            plan = session.impact(edit)
        self.assertEqual(plan["planned"], {"go": "executed"})
        self.assertEqual(plan["reused"], ["stop"])
        self.assertEqual(plan["checked"], [])
        self.assertEqual(session.snapshot(), original)
        self.assertEqual(session.edit(edit)["checked"], list(plan["planned"]))

    def test_guard_conflict(self):
        session = fixture()
        edit = dict(revision=digest(session.snapshot()), transition="never",
                    operation="replace_guard", value=True)
        self.assertEqual(session.impact(edit)["planned"], {"go": "guard_context"})
        self.assertEqual(brief(session.edit(edit))["fault"], "conflict")

    def test_first_difference_and_original_source(self):
        model, origins = build()
        session = Session(model, cases(), origins=origins)
        actions = session.transition("write")["actions"]
        actions[-1]["emit"]["fields"]["previous"] = {"bytes": [16, 9]}
        report = session.edit(dict(revision=digest(model), transition="write",
                                   operation="replace_actions", value=actions))
        info = brief(report)
        self.assertEqual(info["path"], ["trace", 0, "emitted", 0, "fields", "previous", 1])
        self.assertEqual((info["expected"], info["actual"]), (2, 9))
        self.assertEqual(info["sites"], [origins["write"]["actions"][-1]])
        self.assertIn("before", report["counterexample"])
        self.assertEqual(session.snapshot(), model)

    def test_rollback_case_and_failed_proof(self):
        model, origins = build()
        session = Session(model, cases(), origins=origins)
        actions = session.transition("write")["actions"]
        actions.append({"let": {"name": "extra", "value": 1}})
        edit = dict(revision=digest(model), transition="write", operation="replace_actions", value=actions)
        previous = session.query()
        with patch("formal_spec_agent.lean_timed07.verify", side_effect=ValueError("kernel failure")):
            with self.assertRaisesRegex(ValueError, "kernel failure"):
                session.edit(edit, lean_out="unused")
        self.assertEqual(session.query(), previous)
        self.assertEqual(session.snapshot(), model)
        model["transitions"].append(dict(model["transitions"][0], id="unused", guard=False))
        session = Session(model, cases())
        edit.update(transition="unused", revision=digest(model))
        plan = session.impact(edit)
        self.assertFalse(plan["covered"])
        self.assertEqual(plan["planned"], {"replace": "rollback"})
        self.assertEqual(session.edit(edit)["status"], "uncovered")
