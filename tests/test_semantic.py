import unittest

from formal_spec_agent.semantic import Session, digest
from protocol_lab.ir import Machine, ModelError
from test_locals07 import sample


def fixture():
    model = sample()
    model["events"]["stop"] = dict(origin="application", fields={})
    rule = model["transitions"][0]
    model["transitions"].extend([dict(rule, id="never", guard=False, actions=[]),
                                 dict(rule, id="stop", event="stop", actions=[])])
    model["invariants"] = [{"id":"positive", "requirements":["R"],
                            "assert":{"op":"ge", "args":[{"var":"n"}, 0]}}]
    cases = []
    for event, fields in [("go", {"$local0": 5}), ("stop", {})]:
        m = Machine(model)
        initial = dict(m.snapshot(), now_ms=0)
        m.dispatch(event, fields)
        after = dict(m.snapshot(), now_ms=0)
        trace = [dict(rule=event, event=m.trace[0]["event"], at_ms=0, after=after,
                      emitted=m.trace[0]["emitted"])]
        step = dict(kind="dispatch", event=event, fields=fields, at_ms=0,
                    expected=dict(status="ok", after=after, trace=trace))
        cases.append(dict(id=event, initial=initial, steps=[step]))
    return Session(model, cases)


class EditTests(unittest.TestCase):
    def test_index(self):
        s = fixture()
        q = s.query(variable="buf")
        self.assertEqual(list(q["rules"]), ["go"])
        self.assertEqual(q["rules"]["go"]["writes"], ["buf", "n"])
        self.assertEqual(s.query(variable="n")["invariants"], ["positive"])

    def test_sibling_and_atomicity(self):
        s = fixture()
        before = s.snapshot()
        report = s.edit(dict(revision=digest(before), transition="never",
                             operation="replace_guard", value=True))
        self.assertEqual(report["status"], "rejected")
        self.assertEqual(report["counterexample"]["case"], "go")
        self.assertIn("Overlapping", report["counterexample"]["actual"]["error"])
        self.assertEqual(s.snapshot(), before)

    def test_replay_and_stale_revision(self):
        s = fixture()
        actions = s.transition("go")["actions"]
        actions.append({"let": {"name": "more", "value": 3}})
        edit = dict(revision=s.query()["revision"], transition="go",
                    operation="replace_actions", value=actions)
        report = s.edit(edit)
        self.assertEqual(report["checked"], ["go"])
        self.assertEqual(report["reused"], ["stop"])
        self.assertEqual(report["affected_invariants"], ["positive"])
        self.assertEqual(report["status"], "replay_passed")
        with self.assertRaisesRegex(ValueError, "Stale"):
            s.edit(edit)
        actions.clear()
        self.assertTrue(s.transition("go")["actions"])

    def test_bad_type_and_uncovered(self):
        s = fixture()
        original = s.snapshot()
        edit = dict(revision=digest(original), transition="never", operation="replace_actions",
                    value=[{"let": {"name": "more", "value": 3}}])
        self.assertEqual(s.edit(edit)["status"], "uncovered")
        edit["value"] = [{"set": {"var": "n", "value": False}}]
        with self.assertRaises(ModelError):
            s.edit(edit)
        self.assertEqual(s.snapshot(), original)

    def test_expected_payload(self):
        s = fixture()
        actions = s.transition("go")["actions"]
        actions[-1]["emit"]["fields"]["data"] = {"var":"buf"}
        report = s.edit(dict(revision=s.query()["revision"], transition="go",
                             operation="replace_actions", value=actions))
        error = report["counterexample"]
        self.assertEqual(error["actual"]["trace"][0]["emitted"][0]["fields"]["data"], [9])
        self.assertEqual(error["expected"]["trace"][0]["emitted"][0]["fields"]["data"], [7,8])
