"""Fixed layouts, checked scalar declarations and bounded structural expansion."""
from dataclasses import dataclass
from . import ir_builder as B
from .hir import Expr, expect, literal


def _shift(byte, bits):
    # Extract floor(byte / 2^bits) using existing big-endian packing.
    if bits == 0:
        return byte
    if bits == 8:
        return literal(0)
    return Expr("int", B.b_at(B.pack16be(B.mul_(byte.node, 1 << (8 - bits))), 0))


def octet_bits(byte, low, width):
    byte = expect(byte, "int")
    if not (0 <= low < 8 and 1 <= width <= 8 - low):
        raise ValueError("Invalid octet range")
    lower = _shift(byte, low)
    return lower if low + width == 8 else lower - _shift(byte, low + width) * (1 << width)


@dataclass(frozen=True)
class UInt:
    width: int

    def __post_init__(self):
        if type(self.width) is not int or not 1 <= self.width <= 32:
            raise ValueError("Supported unsigned widths are 1..32")

    def valid(self, value):
        x = expect(value, "int")
        return (x >= 0) & (x < (1 << self.width))

    def wrap(self, value):
        word = Expr("bytes", B.pack32be(expect(value, "int").node))
        count = (self.width + 7) // 8
        result = octet_bits(word.at(4 - count), 0, self.width - 8 * (count - 1))
        for i in range(5 - count, 4):
            result = result * 256 + word.at(i)
        return result


class Enum:
    def __init__(self, **members):
        if not members or any(type(v) is not int for v in members.values()):
            raise ValueError("Expected integer enum members")
        if len(set(members.values())) != len(members):
            raise ValueError("Ambiguous enum")
        self.members = members

    def valid(self, value):
        result = literal(False)
        for n in self.members.values():
            result = result | (expect(value, "int") == n)
        return result


@dataclass(frozen=True)
class Array:
    element: object
    count: int

    def __post_init__(self):
        if type(self.count) is not int or not 1 <= self.count <= 256:
            raise ValueError("Fixed array length must be in 1..256")

    def unroll(self, fn):
        return tuple(fn(i) for i in range(self.count))

    def _slots(self, block, prefix):
        kind = "int" if isinstance(self.element, (UInt, Enum)) else self.element
        if type(kind) is not str:
            raise TypeError("Indexed access requires scalar elements")
        return self.unroll(lambda i: expect(block.var(f"{prefix}.{i}"), kind))

    def read(self, block, prefix, index, default):
        """Return (in_bounds, value). The balanced selection keeps depth logarithmic."""
        slots = self._slots(block, prefix)
        x = expect(index, "int")
        valid = (x >= 0) & (x < self.count)

        def select(lo, hi):
            if hi - lo == 1:
                return slots[lo]
            mid = (lo + hi) // 2
            return (x < mid).choose(select(lo, mid), select(mid, hi))

        return valid, valid.choose(select(0, self.count), default)

    def write(self, block, prefix, index, value):
        """Capture index and value before any slot is updated. Invalid indices do nothing."""
        slots = self._slots(block, prefix)
        x, v = expect(index, "int"), expect(value, slots[0].kind)
        x = block.capture(x)
        valid = (x >= 0) & (x < self.count)
        v = block.capture(valid.choose(v, slots[0]))
        for i, old in enumerate(slots):
            block.set(f"{prefix}.{i}", (x == i).choose(v, old))
        return valid

    def fold(self, block, prefix, initial, fn):
        slots = self._slots(block, prefix)
        return block.fold(self.count, initial, lambda acc, i: fn(acc, slots[i]))


class Struct:
    def __init__(self, **members):
        self.members = members

    def declare(self, schema, prefix, initial, requirements):
        """Flatten state, retaining range constraints as Core invariants."""
        variables, checks = {}, []

        def add(name, ty, value):
            if isinstance(ty, Array):
                if len(value) != ty.count:
                    raise ValueError(name)
                ty.unroll(lambda i: add(f"{name}.{i}", ty.element, value[i]))
            elif isinstance(ty, Struct):
                if value.keys() != ty.members.keys():
                    raise ValueError(name)
                for key, child in ty.members.items():
                    if not key or "." in key:
                        raise ValueError(key)
                    add(f"{name}.{key}", child, value[key])
            else:
                if name in schema["variables"] or name in variables:
                    raise ValueError(name)
                if isinstance(ty, (UInt, Enum)):
                    if type(value) is not int or not (0 <= value < 1 << ty.width if isinstance(ty, UInt)
                                                       else value in ty.members.values()):
                        raise ValueError(name)
                    predicate = ty.valid(Expr("int", B.var(name)))
                    checks.append(B.inv("domain." + name, predicate.node, requirements))
                    ty = "int"
                variables[name] = dict(type=ty, initial=value)
        add(prefix, self, initial)
        schema["variables"].update(variables)
        schema["invariants"].extend(checks)


@dataclass(frozen=True)
class BitField:
    """Little counts from the LSB, big from the MSB of the first octet."""
    offset: int
    width: int
    order: str = "little"

    def __post_init__(self):
        UInt(self.width)
        if type(self.offset) is not int or self.offset < 0 or self.order not in ("little", "big"):
            raise ValueError("Invalid bit field")

    def chunks(self):
        for index, low, n, shift in pieces(self.offset, self.width):
            if self.order == "big":
                yield index, 8 - low - n, n, self.width - shift - n
            else:
                yield index, low, n, shift


class Packet:
    """Fixed-size packet. Legacy pairs retain their little-endian meaning."""
    def __init__(self, size, **fields):
        if type(size) is not int or not 1 <= size <= 4096:
            raise ValueError("Invalid packet length")
        self.size, self.fields = size, fields
        self._layout = {}
        used = set()
        for name, spec in fields.items():
            field = spec if isinstance(spec, BitField) else BitField(*spec)
            if field.offset + field.width > size * 8:
                raise ValueError(name)
            for index, low, n, _ in field.chunks():
                bits = set(range(index * 8 + low, index * 8 + low + n))
                if used & bits:
                    raise ValueError("Overlapping fields")
                used.update(bits)
            self._layout[name] = field

    def parse(self, data):
        data = expect(data, "bytes")
        values = {}
        for name, field in self._layout.items():
            result = literal(0)
            for i, low, n, shift in field.chunks():
                result = result + octet_bits(data.at(i), low, n) * (1 << shift)
            values[name] = result
        return data.length() >= self.size, values

    def serialize(self, **values):
        if values.keys() != self.fields.keys():
            raise ValueError("Packet fields mismatch")
        predicates = []
        octets = [literal(0)] * self.size
        for name, field in self._layout.items():
            x = expect(values[name], "int")
            predicates.append(UInt(field.width).valid(x))
            packed = Expr("bytes", B.pack32be(x.node))
            for i, low, n, shift in field.chunks():
                # Extract from the source word, crossing an octet if necessary.
                pos, start = divmod(shift, 8)
                first = min(n, 8 - start)
                v = octet_bits(packed.at(3 - pos), start, first)
                if first < n:
                    v = v + octet_bits(packed.at(2 - pos), 0, n - first) * (1 << first)
                octets[i] = octets[i] + v * (1 << low)
        parts = [B.pack8(x.node) for x in octets]
        while len(parts) > 1:
            parts = [B.b_concat(*parts[i:i+2]) for i in range(0, len(parts), 2)]
        while len(predicates) > 1:
            predicates = [a & b for a, b in zip(predicates[::2], predicates[1::2])] + (
                predicates[-1:] if len(predicates) % 2 else [])
        return predicates[0] if predicates else literal(True), Expr("bytes", parts[0])


def pieces(offset, width):
    shift = 0
    while shift < width:
        index, low = divmod(offset + shift, 8)
        n = min(8 - low, width - shift)
        yield index, low, n, shift
        shift += n
