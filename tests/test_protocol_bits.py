import unittest
from formal_spec_agent.bitvec import BitVec
from formal_spec_agent.hir import Expr
from formal_spec_agent.lean_protocol import audit_source, unique
from protocol_lab.ir import evaluate, infer


class Bits(unittest.TestCase):
    def test_fields_and_shifts(self):
        x = BitVec(8,Expr('int',{'event':'x'}))
        schema = dict(ir_version='0.6',events={'a':{'fields':{'x':'int'}}})
        ops=[x.extract(0,3),x.extract(4,4).concat(x.extract(0,4)),x<<4,x>>4,
             x & BitVec(8,15), x | BitVec(8,3), x ^ BitVec(8,8), ~x, x<<8,x>>9]
        for a in ops:
            self.assertEqual(infer(a.value.node,schema,'a'),'int')
        for n in range(256):
            vals=[evaluate(a.value.node,None,{'fields':{'x':n}}) for a in ops]
            self.assertEqual(vals,[n&7,n,n<<4&255,n>>4,n&15,n|3,n^8,255-n,0,0])

    def test_width(self):
        x=BitVec(32,0xfedcba98)
        self.assertEqual(evaluate(x.extract(5,23).value.node,None), (0xfedcba98>>5)&0x7fffff)
        self.assertEqual(evaluate(BitVec(7,-1).value.node,None),127)
        for f in [lambda: BitVec(0,1),lambda: x.extract(30,3),lambda: x.extract(-1,1),
                  lambda: x << -1,lambda: x.concat(x),lambda: x.extract(0,False)]:
            with self.assertRaises(ValueError): f()
        with self.assertRaises(TypeError): x ^ BitVec(7,1)
        with self.assertRaises(TypeError): bool(x)

    def test_claim_binding(self):
        self.assertIn('theorem Q : ProtocolClaims.Q := ProtocolProofs.Q',audit_source(['Q']))
        with self.assertRaises(ValueError): unique([('a',1),('a',2)])
