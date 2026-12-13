import unittest

from formal_spec_agent.hir import Block, compile_model, literal, pure, seq
from formal_spec_agent.layout import Array, Enum, Packet, Struct, UInt, octet_bits
from protocol_lab.ir import Machine, ModelError, evaluate
from test_locals07 import sample


def concrete(e):
    return evaluate(e.node, None)


class HirTests(unittest.TestCase):
    def test_truth_and_type_errors(self):
        for fn in (bool, int, len, iter, hash):
            with self.assertRaises(TypeError):
                fn(literal(1))
        with self.assertRaises(TypeError):
            literal(True) + 1
        with self.assertRaises(TypeError):
            literal(1) == True
        with self.assertRaises(ValueError):
            seq(-1)
        self.assertEqual(concrete(seq(2**32-1) + 2), 1)

    def test_numeric_boundaries(self):
        for width in range(1, 33):
            ty = UInt(width)
            for x in (-2**63, -1, 0, 1, 2**width-1, 2**width, 2**63-1):
                self.assertEqual(concrete(ty.wrap(x)), x % (1 << width))
                self.assertEqual(concrete(ty.valid(x)), 0 <= x < (1 << width))

    def test_octets(self):
        for low in range(8):
            for width in range(1, 9-low):
                for b in range(256):
                    self.assertEqual(concrete(octet_bits(b, low, width)), b >> low & ((1 << width)-1))

    def test_crossing_fields(self):
        with self.assertRaises(ValueError):
            Packet(2, x=(0, 9), y=(8, 4))
        packet = Packet(3, a=(0, 3), b=(3, 17), c=(20, 4))
        self.assertFalse(concrete(packet.parse(b"")[0]))
        self.assertFalse(concrete(packet.serialize(a=8, b=0, c=0)[0]))
        for n in (0, 1, 101010, 131071):
            values = dict(a=5, b=n, c=11)
            valid, encoded = packet.serialize(**values)
            self.assertTrue(concrete(valid))
            raw = bytes(concrete(encoded))
            self.assertEqual(raw, (5 | n << 3 | 11 << 20).to_bytes(3, "little"))
            ok, fields = packet.parse(raw)
            self.assertTrue(concrete(ok))
            self.assertEqual({k: concrete(v) for k, v in fields.items()}, values)

    def test_pure(self):
        model = sample()
        block = Block(model, "go")
        with self.assertRaises(ValueError):
            pure("int", result="int")(lambda x: x + block.var("n"))

        @pure("int", "int", result="int")
        def plus(a, b):
            return a + b

        val = block.call(plus, block.var("n"), block.field("$local0"))
        block.set("n", 0)
        block.set("n", val)
        rule = block.rule("sum", "S", "S", True, ["R"])
        ready, sources = compile_model(model, [(block, rule)])
        machine = Machine(ready)
        machine.dispatch("go", {"$local0": 5})
        self.assertEqual(machine.values["n"], 8)
        self.assertEqual(sources["sum"]["actions"][0]["helper"], "plus")
        self.assertEqual(sources["sum"]["requirements"]["R"], model["requirements"]["R"])

    def test_state_layout(self):
        model = sample()
        layout = Struct(slots=Array(Struct(count=UInt(4)), 2), mode=Enum(idle=0, busy=2))
        layout.declare(model, "dev", dict(slots=[dict(count=3), dict(count=4)], mode=0), ["R"])
        machine = Machine(model)
        self.assertEqual(machine.values["dev.slots.1.count"], 4)
        for key, value in [("dev.slots.0.count", 16), ("dev.mode", 1)]:
            with self.assertRaises(ModelError):
                Machine(model, {key: value})
