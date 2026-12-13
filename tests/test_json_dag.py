import json
from pathlib import Path
import tempfile
import unittest

from protocol_lab.ir import Machine, ModelError, load
from protocol_lab.json_dag import compact, decode, encode
from protocol_lab.model_identity import model_hash

EXAMPLE = Path(__file__).resolve().parents[1] / "examples/lean-typed-efsm"


class DagTests(unittest.TestCase):
    def setUp(self):
        self.tree = load(EXAMPLE / "model.json")
        self.doc = encode(self.tree)
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name) / "packed.json"
        self.path.write_text(compact(self.doc))

    def test_roundtrip_order_hash_and_determinism(self):
        other = load(self.path)
        self.assertEqual(compact(other), compact(self.tree))
        self.assertEqual(model_hash(other), model_hash(self.tree))
        self.assertEqual(compact(encode(other)), self.path.read_text())

    def test_trace(self):
        a, b = Machine(self.tree), Machine(load(self.path))
        for step in json.loads((EXAMPLE / "cases.json").read_text())[0]["steps"]:
            for machine in (a, b):
                machine.dispatch(step["event"], step["fields"])
                self.assertEqual(machine.values, step["expected"]["after"]["variables"])
            self.assertEqual(a.trace, b.trace)

    def test_ordered_actions_do_not_cache_results(self):
        m = self.tree
        expr = {"op": "add", "args": [{"var": "n"}, 1]}
        rule = m["transitions"][0]
        rule.update(guard=True, actions=[{"set": {"var": "n", "value": expr}}] * 2)
        m.update(transitions=[rule], invariants=[])
        doc = encode(m)
        self.assertEqual(len(doc["expressions"]), 1)
        restored = decode(doc)
        first, second = restored["transitions"][0]["actions"]
        self.assertIsNot(first["set"]["value"], second["set"]["value"])
        machine = Machine(restored)
        machine.dispatch(rule["event"], json.loads((EXAMPLE / "cases.json").read_text())[0]["steps"][0]["fields"])
        self.assertEqual(machine.values["n"], 2)

    def test_cycles_forward_and_invalid_indices(self):
        for index in [0, 1, -1, True, None, "0", 0.0]:
            with self.subTest(index=index), self.assertRaises(ModelError):
                self.doc["expressions"][0]["args"] = [{"$ref": index}]
                self.path.write_text(compact(self.doc))
                load(self.path)

    def test_exponential_expansion(self):
        pool = [{"op": "add", "args": [1, 2]}]
        for i in range(40):
            pool.append({"op": "add", "args": [{"$ref": i}] * 2})
        self.doc["expressions"] = pool
        with self.assertRaisesRegex(ValueError, "expansion"):
            decode(self.doc)

    def test_unused_node(self):
        self.doc["expressions"].append({"op": "add", "args": [1, 2]})
        with self.assertRaisesRegex(ValueError, "Unused"):
            decode(self.doc)

    def test_base_overlay(self):
        overlay = self.path.with_name("overlay.json")
        overlay.write_text(compact({"extends": self.path.name, "ir_version": "0.6"}))
        self.assertEqual(load(overlay), self.tree)

    def test_unknown_encoding(self):
        self.doc["encoding"] = "json-dag-v99"
        self.path.write_text(compact(self.doc))
        with self.assertRaises(ModelError):
            load(self.path)
