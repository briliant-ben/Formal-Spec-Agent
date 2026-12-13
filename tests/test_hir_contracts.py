from copy import deepcopy
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from benchmarks.hir_packet import build, cases
from formal_spec_agent.codegen_lib import generate_lib
from formal_spec_agent.hir import Block, Expr, Helpers, compile_model, pure
from formal_spec_agent.interfaces import check_interfaces
from formal_spec_agent.layout import Array, BitField, Packet, UInt
from formal_spec_agent.semantic import Session, SourceIndex, digest
from formal_spec_agent.system_codegen import generate_system
from protocol_lab.ir import Machine, evaluate
from protocol_lab.json_dag import decode, encode
from test_locals07 import sample


class Authoring(unittest.TestCase):
    def test_network_order_reference(self):
        for order in ("little", "big"):
            for offset in range(8):
                for width in range(1, 33):
                    packet = Packet(5, x=BitField(offset, width, order))
                    x = 0xa53c719b & ((1 << width) - 1)
                    shift = offset if order == "little" else 40 - offset - width
                    raw = (x << shift).to_bytes(5, order)
                    fits, encoded = packet.serialize(x=x)
                    self.assertTrue(evaluate(fits.node, None))
                    self.assertEqual(bytes(evaluate(encoded.node, None)), raw)
                    valid, fields = packet.parse(raw)
                    self.assertTrue(evaluate(valid.node, None))
                    self.assertEqual(evaluate(fields["x"].node, None), x)
        with self.assertRaises(ValueError):
            Packet(1, low=(0, 1), also_low=BitField(7, 1, "big"))
        with self.assertRaises(ValueError):
            BitField(0, 2, "native")

    def test_helper_scope_and_type(self):
        left, right = Helpers(), Helpers()

        @left.define("int", result="int")
        def bump(v):
            return v + 1

        def duplicate(x):
            return x
        duplicate.__name__ = "bump"
        with self.assertRaises(ValueError):
            left.define("int", result="int")(duplicate)
        with self.assertRaises(ValueError):
            right.resolve("bump")
        with self.assertRaises(TypeError):
            pure("int", result="bool")(lambda x: Expr("bool", x.node))
        b = Block(sample(), "go", helpers=left)
        with self.assertRaises(TypeError):
            b.call("bump", True)
        self.assertFalse(b.actions)
        self.assertEqual(b.call("bump", 3).kind, "int")
        self.assertEqual(b.origins[0]["definition"], bump.definition)

    def test_fold_limits_and_rollback(self):
        b = Block(sample(), "go")
        for n in (0, True, 257):
            with self.assertRaises(ValueError):
                b.fold(n, 0, lambda a, i: a + 1)
        with self.assertRaises(TypeError):
            b.fold(4, 0, lambda a, i: True if i == 2 else a + 1)
        self.assertEqual((b.names, b.actions, b.origins), (set(), [], []))
        b.set("n", b.fold(256, 0, lambda a, i: a + 1))
        m, _ = compile_model(sample(), [(b, b.rule("fold", "S", "S", True, ["R"]))])
        machine = Machine(m)
        machine.dispatch("go", {"$local0": 0})
        self.assertEqual(machine.values["n"], 256)

    def test_aliasing_and_bounds(self):
        model, _ = build()
        slots = Array(UInt(12), 3)
        for index in (-1, 0, 2, 3):
            b = Block(model, "update")
            valid, val = slots.read(b, "bank.slots", index, 9)
            machine = Machine(model)
            self.assertEqual(evaluate(valid.node, machine), 0 <= index < 3)
            self.assertEqual(evaluate(val.node, machine), index + 1 if 0 <= index < 3 else 9)
            slots.write(b, "bank.slots", index, 7)
            m, _ = compile_model(model, [(b, b.rule("set", "ready", "ready", True, ["SET"]))])
            machine = Machine(m)
            machine.dispatch("update", {"frame": []})
            self.assertEqual(list(machine.values.values()), [7 if i == index else i+1 for i in range(3)])
        b = Block(model, "update")
        slots.write(b, "bank.slots", b.var("bank.slots.0") - 1, 3)
        m, _ = compile_model(model, [(b, b.rule("set", "ready", "ready", True, ["SET"]))])
        machine = Machine(m)
        machine.dispatch("update", {"frame": []})
        self.assertEqual(list(machine.values.values()), [3, 2, 3])

    def test_provenance(self):
        m, src = build()
        m = decode(encode(m))
        session = Session(m, cases(), origins=src)
        lookup = SourceIndex(m, src)
        node = next(i for i, n in enumerate(lookup.graph.nodes) if n.tag == "event" and n.value == "frame")
        uses = session.query(node=node, requirement="SET")["uses"]
        self.assertGreater(len(uses), 1)
        self.assertTrue(all(u["site"]["file"] == "hir_packet.py" for u in uses))
        self.assertEqual(uses[0]["requirements"]["SET"]["source"], "registers §1")
        actions = session.transition("write")["actions"]
        actions[-1]["emit"]["fields"]["total"] = 42
        patch = dict(operation="replace_actions", transition="write", value=actions, revision=digest(m))
        result = session.edit(patch)
        self.assertEqual(result["status"], "rejected")
        trace = result["counterexample"]["baseline"]
        self.assertEqual(trace["changes"][0]["site"], src["write"]["actions"][-1])
        self.assertEqual(session.snapshot(), m)
        m["transitions"][0]["actions"] = actions
        with self.assertRaisesRegex(ValueError, "Stale"):
            Session(m, [], origins=src)

    @unittest.skipUnless(shutil.which("cc"), "C99 required")
    def test_register_native(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            path = root / "model.json"
            path.write_text(json.dumps(encode(build()[0])))
            lib = root / "lib"
            generate_lib(path, lib, prefix="bank")
            (lib / "driver.c").write_text(DRIVER)
            subprocess.run(["cc", "-std=c99", "-Os", "-Wall", "-Wextra", "-Werror",
                            "bank.c", "driver.c", "-o", "driver"], cwd=lib, check=True)
            subprocess.run(["./driver"], cwd=lib, check=True)


DRIVER = """
#include "bank.h"
#include <assert.h>
static int seen;
static void reply(void *ctx, int id, const fsa_val_t *v, int n) {
    (void)ctx;
    assert(id == 0 && n == 2 && v[1].bytes.len == 2);
    assert(v[0].i64 == (seen ? 4 : 2752));
    assert(v[1].bytes.ptr[0] == (seen ? 0x1a : 0x10));
    assert(v[1].bytes.ptr[1] == (seen ? 0xbc : 2));
    ++seen;
}
int main(void) {
    bank_machine_t m;
    assert(bank_init(&m) == FSA_OK);
    uint8_t raw[][2] = {{0x1a,0xbc},{0x30,1},{0x10,0},{0x10,0}};
    for(int i=0; i<4; i++) {
        fsa_val_t arg = fsa_val_bytes(raw[i], i == 2 ? 1 : 2);
        int rc = bank_step(&m, i+1, 0, &arg, 1, reply, NULL, NULL);
        assert(rc == ((i == 1 || i == 2) ? -FSA_ERR_UNCOVERED : FSA_OK));
    }
    assert(seen == 2);
}
"""


class Interfaces(unittest.TestCase):
    def setUp(self):
        self.src = sample()
        self.dst = sample()
        self.dst["events"]["take"] = dict(origin="application", fields=dict(raw="bytes", size="int"))
        self.models = dict(left=self.src, right=self.dst)
        self.route = dict(kind="singleton", target="right", event="take",
                          args=dict(size=dict(from_field="n"), raw=dict(from_field="data")))
        self.recipe = dict(schema="fsa-system-v1", system_name="link",
                           modules={key: dict(model=key+".json", prefix=key) for key in self.models},
                           routes={"left.out": self.route})

    def test_named_reorders_without_mutating(self):
        expected = deepcopy(self.recipe)
        checked = check_interfaces(self.recipe, self.models)
        self.assertEqual(expected, self.recipe)
        self.assertEqual(checked["routes"]["left.out"]["args"],
                         [dict(from_field="data"), dict(from_field="n")])
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name, model in self.models.items():
                (root / (name+".json")).write_text(json.dumps(model))
            path = root / "system.json"
            path.write_text(json.dumps(self.recipe))
            named = generate_system(path, root / "named")
            path.write_text(json.dumps(checked))
            positional = generate_system(path, root / "positional")
            self.assertEqual(named["outputs"], positional["outputs"])
            self.route["args"]["size"] = dict(from_field="data")
            path.write_text(json.dumps(self.recipe))
            with self.assertRaisesRegex(ValueError, "size.*expects int"):
                generate_system(path, root / "invalid")
            self.assertFalse((root / "invalid").exists())

    def test_failures(self):
        for args in ([], [dict(from_field="n"), dict(from_field="data")],
                     dict(raw=dict(bytes=[256]), size=dict(int=0)),
                     dict(raw=dict(bytes=[]), size=dict(int=True)),
                     dict(raw=dict(bytes=[]), size=dict(from_field="n", int=0)),
                     dict(raw=dict(bytes=[]), wrong=dict(int=0))):
            self.route["args"] = args
            with self.subTest(args=args), self.assertRaises(ValueError):
                check_interfaces(self.recipe, self.models)

    def test_indirect_checks(self):
        self.recipe["routes"]["left.out"] = dict(kind="lookup_chain", attempts=[], on_miss=self.route)
        self.dst["events"]["take"]["origin"] = "timer"
        with self.assertRaisesRegex(ValueError, "on_miss.*timer"):
            check_interfaces(self.recipe, self.models)
        self.dst["events"]["take"]["origin"] = "application"
        self.route.update(kind="match", match_vars=[dict(var="buf", from_field="n")])
        with self.assertRaisesRegex(ValueError, "match buf expects bytes"):
            check_interfaces(self.recipe, self.models)
        self.route.pop("match_vars")
        self.recipe["entrypoints"] = [dict(name="bad", target="right", event="take", params=[])]
        with self.assertRaisesRegex(ValueError, "entrypoint bad"):
            check_interfaces(self.recipe, self.models)
        self.recipe.pop("entrypoints")
        self.recipe["architecture_hooks"] = dict(actor="right", actor_start_ev="take")
        with self.assertRaisesRegex(ValueError, "actor_start_ev"):
            check_interfaces(self.recipe, self.models)
