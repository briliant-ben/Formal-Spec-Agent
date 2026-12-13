from pathlib import Path
import tempfile
import unittest

from formal_spec_agent.capabilities import inspect_model
from formal_spec_agent.codegen_lib import generate_lib
from protocol_lab.json_dag import compact, encode
from test_lean_examples07 import cases
from test_locals07 import sample
from test_semantics07 import timed


class AdmissionTests(unittest.TestCase):
    def test_distinguishes_proof_scopes(self):
        rows = inspect_model(timed())["backends"]
        self.assertEqual(rows["lean-actions07"]["status"], "accepted")
        self.assertEqual(rows["lean-examples07"]["status"], "rejected")
        self.assertEqual(rows["native-line"]["status"], "rejected")
        self.assertEqual(rows["c99-library"]["status"], "accepted")
        self.assertEqual(inspect_model(sample())["backends"]["lean-examples07"]["status"], "needs_cases")
        self.assertEqual(inspect_model(sample(), cases())["backends"]["lean-examples07"]["status"], "accepted")

    def test_native_identity_binds_order_and_options(self):
        m = sample()
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)

            def render(name, data, fast=False):
                path = root / (name + ".json")
                path.write_text(compact(data))
                return generate_lib(path, root / name, prefix="cap", fast_dispatch=fast)

            a = render("a", m)
            b = render("b", encode(m))
            c = render("c", m, True)
            m["messages"]["out"]["fields"] = {"data": "bytes", "n": "int"}
            d = render("d", m)
            self.assertEqual(a["model_semantic_sha256"], d["model_semantic_sha256"])
            self.assertEqual(a["generation_input_sha256"], b["generation_input_sha256"])
            self.assertNotEqual(a["inputs"], b["inputs"])
            self.assertNotEqual(a["generation_input_sha256"], c["generation_input_sha256"])
            self.assertNotEqual(a["generation_input_sha256"], d["generation_input_sha256"])
            self.assertNotEqual(a["outputs"], d["outputs"])
