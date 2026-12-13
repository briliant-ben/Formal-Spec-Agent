from copy import deepcopy
from dataclasses import FrozenInstanceError
from unittest import TestCase
from unittest.mock import patch

from formal_spec_agent import ir_builder as B
from formal_spec_agent.lean_locals import GraphView
from formal_spec_agent.lean_timed07 import TimedView
from protocol_lab import ir
from protocol_lab.json_dag import encode, decode
from protocol_lab.typed_dag import compile_graph, _project
from test_locals07 import sample
from test_semantics07 import timed


def root(graph, *path):
    return next(i for i, r in enumerate(graph.roots) if r.path == path)


class GraphTests(TestCase):
    def test_immutable_topological_deterministic(self):
        m = timed()
        g = compile_graph(m)
        self.assertEqual(g, compile_graph(decode(encode(m))))
        self.assertEqual(hash(g), hash(compile_graph(m)))
        for i, n in enumerate(g.nodes):
            self.assertTrue(all(0 <= c < i for c in n.children))
        with self.assertRaises(FrozenInstanceError):
            g.nodes[0].kind = "bytes"
        m["transitions"][0]["actions"][1]["set"]["value"]["bytes"].append(44)
        self.assertEqual(g, compile_graph(timed()))
        self.assertNotEqual(g, compile_graph(m))

    def test_one_evaluation_per_root_and_fresh_reads(self):
        m = sample()
        child = B.add_(B.var("n"), 1)
        expr = B.add_(child, deepcopy(child))
        m["transitions"][0]["actions"] = [B.act_set("n", expr), B.act_set("n", deepcopy(expr))]
        g = compile_graph(m)
        self.assertEqual(g.roots[1].node, g.roots[2].node)
        self.assertLess(len(g.nodes), g.occurrences)
        machine = ir.Machine(m)
        event = dict(name="go", fields={"$local0": 0})
        with patch.object(ir, "evaluate_operator", wraps=ir.evaluate_operator) as visit:
            machine.values["n"] = g.evaluate(1, machine, event)
            self.assertEqual(visit.call_count, 2)
        self.assertEqual(g.evaluate(2, machine, event), 18)
        projection = _project(m, separate_roots=True)
        a, b = [act["set"]["value"] for act in projection.model["transitions"][0]["actions"]]
        self.assertIsNot(a, b)
        self.assertIs(a["args"][0], b["args"][1])
        self.assertEqual(projection.indices[id(a)], projection.indices[id(b)])

    def test_scopes_and_literal_separation(self):
        m = sample()
        m["events"]["other"] = dict(origin="application", fields={"$local0": "bool"})
        for name in ["go", "other"]:
            actions = [B.act_let("x", B.ev("$local0")), B.act_let("y", B.local("x")),
                       B.act_let("a", 1), B.act_let("b", B.seq_lit(1))]
            m["transitions"].append(B.rule(name+"2", "S", "S", name, False, actions, ["R"]))
        g = compile_graph(m)
        kinds = {(n.tag, n.kind, n.scope) for n in g.nodes}
        self.assertIn(("literal", "bool", None), kinds)
        self.assertIn(("literal", "int", None), kinds)
        self.assertIn(("seq", "seq32", None), kinds)
        for event, kind in [("go", "int"), ("other", "bool")]:
            self.assertIn(("event", kind, event), kinds)
            self.assertIn(("local", kind, event+"2"), kinds)
        idx = root(g, "transitions", 1, "actions", 1, "let", "value")
        self.assertEqual(g.evaluate(idx, ir.Machine(m), {"name": "go"}, {"x": 4}), 4)
        with self.assertRaises(ValueError):
            g.evaluate(idx, ir.Machine(m), {"name": "other"}, {"x": 4})

    def test_lazy_checked_arithmetic(self):
        m = sample()
        expr = B.ite_(B.eq_(B.var("n"), 3), 42, B.add_(2**63-1, 1))
        m["transitions"][0]["actions"] = [B.act_set("n", expr)]
        g = compile_graph(m)
        machine = ir.Machine(m, checked_i64=True)
        ev = dict(name="go", fields={})
        self.assertEqual(g.evaluate(1, machine, ev), 42)
        machine.values["n"] = 4
        with self.assertRaises(ir.IntegerOverflow):
            g.evaluate(1, machine, ev)
        machine.checked_i64 = False
        self.assertEqual(g.evaluate(1, machine, ev), 2**63)

    def test_rejects_bad_input(self):
        for bad in (B.local("missing"), B.add_(True, 1), {"bytes": [True]}):
            m = sample()
            m["transitions"][0]["actions"] = [B.act_let("x", bad)]
            with self.assertRaises(ir.ModelError):
                compile_graph(m)

    def test_reference_values_and_lean_kinds(self):
        m = timed()
        g = compile_graph(m)
        machine = ir.Machine(m)
        for i, entry in enumerate(g.roots):
            expr = m
            for key in entry.path:
                expr = expr[key]
            ev = dict(name=entry.event, fields={"$local0": 5})
            bindings = dict(old=[1], saved=7, sum=13)
            self.assertEqual(g.evaluate(i, machine, ev, bindings), ir.evaluate(expr, machine, ev, bindings))
        view = TimedView(m)
        with self.assertRaises(ValueError):
            view.v.build()
        view.program()
        self.assertIsInstance(view.v, GraphView)
        self.assertEqual(set(view.v.compiled), set(view.projection.indices.values()))
        idx = root(g, "transitions", 0, "actions", 0, "let", "value")
        g.evaluate(idx, machine, dict(name="go")).append(12)
        self.assertEqual(machine.values["buf"], [7, 8])
