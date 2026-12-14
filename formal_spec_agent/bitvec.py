"""Unsigned fixed-width HIR values lowered to IR 0.6/0.7 integer expressions."""
from dataclasses import dataclass
from . import ir_builder as B
from .hir import Expr, expect, literal
from .layout import UInt, octet_bits


def _combine(parts):
    """Sum disjoint bit weights without a long left-associated chain."""
    while len(parts) > 1:
        parts = [parts[i]+parts[i+1] if i+1 < len(parts) else parts[i]
                 for i in range(0, len(parts), 2)]
    return parts[0]


@dataclass(frozen=True, eq=False)
class BitVec:
    width: int
    value: Expr
    __hash__ = None

    def __init__(self, width, value):
        word = UInt(width)
        val = literal(value % (1 << width)) if type(value) is int else word.wrap(expect(value, 'int'))
        object.__setattr__(self, 'width', width)
        object.__setattr__(self, 'value', val)

    @classmethod
    def _bounded(cls, width, expr):
        # Only for results known to fit by construction.
        UInt(width)
        result = object.__new__(cls)
        object.__setattr__(result, 'width', width)
        object.__setattr__(result, 'value', expect(expr, 'int'))
        return result

    def __bool__(self):
        raise TypeError('Symbolic BitVec cannot control Python branching')

    def _same(self, other):
        if not isinstance(other, BitVec) or self.width != other.width:
            raise TypeError('Equal-width BitVec operands required')

    def __eq__(self, other):
        self._same(other)
        return self.value == other.value

    def __ne__(self, other):
        return ~(self == other)

    def extract(self, low, width):
        if type(low) is not int or type(width) is not int or low < 0 or width < 1 or low+width > self.width:
            raise ValueError('Extraction outside vector')
        word = Expr('bytes', B.pack32be(self.value.node))
        parts = []
        for pos in range(low//8, (low+width-1)//8+1):
            first = max(low, pos*8)
            count = min(low+width, (pos+1)*8)-first
            part = octet_bits(word.at(3-pos), first-pos*8, count)
            parts.append(part*(1 << (first-low)))
        return self._bounded(width, _combine(parts))

    def concat(self, low):
        if not isinstance(low, BitVec):
            raise TypeError('Expected low BitVec')
        return self._bounded(self.width+low.width, self.value*(1 << low.width)+low.value)

    def _binary(self, other, op):
        self._same(other)
        terms = []
        for i in range(self.width):
            x, y = self.extract(i,1).value, other.extract(i,1).value
            terms.append(op(x,y)*(1 << i))
        return self._bounded(self.width, _combine(terms))

    def __and__(self, other):
        return self._binary(other, lambda a,b: a*b)

    def __or__(self, other):
        return self._binary(other, lambda a,b: a+b-a*b)

    def __xor__(self, other):
        return self._binary(other, lambda a,b: (a != b).choose(1,0))

    def __invert__(self):
        return self._bounded(self.width, literal((1 << self.width)-1)-self.value)

    def _shift(self, n, left):
        if type(n) is not int or n < 0:
            raise ValueError('Static nonnegative shift required')
        if n >= self.width:
            return BitVec(self.width,0)
        if n == 0:
            return self
        if left:
            return self.extract(0,self.width-n).concat(BitVec(n,0))
        return self._bounded(self.width,self.extract(n,self.width-n).value)

    def __lshift__(self, n):
        return self._shift(n,True)

    def __rshift__(self, n):
        return self._shift(n,False)
