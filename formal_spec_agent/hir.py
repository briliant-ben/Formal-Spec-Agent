"""Typed construction of Protocol IR expressions and ordered action blocks."""
from copy import deepcopy
from dataclasses import dataclass
import inspect
from pathlib import Path

from protocol_lab.ir import value_ok, validate
from . import ir_builder as B


@dataclass(frozen=True, eq=False)
class Expr:
    kind: str
    node: object
    __hash__ = None

    def __bool__(self):
        raise TypeError("Symbolic condition: use &, |, ~ or choose(), never Python if/and/or")

    def _binary(self, other, kind, result, builder):
        return Expr(result, builder(expect(self, kind).node, expect(other, kind).node))

    def __eq__(self, other):
        return self._binary(other, self.kind, "bool", B.eq_)

    def __ne__(self, other):
        return ~(self == other)

    def __invert__(self):
        return Expr("bool", B.not_(expect(self, "bool").node))

    def __and__(self, other):
        return self._binary(other, "bool", "bool", B.and_)

    def __or__(self, other):
        return self._binary(other, "bool", "bool", B.or_)

    def __add__(self, other):
        if self.kind == "seq32":
            return Expr("seq32", B.seq_add_(self.node, expect(other, "int").node))
        if self.kind == "bytes":
            return self._binary(other, "bytes", "bytes", B.b_concat)
        return self._binary(other, "int", "int", B.add_)

    def __sub__(self, other):
        return self._binary(other, "int", "int", B.sub_)

    def __mul__(self, other):
        return self._binary(other, "int", "int", B.mul_)

    def __ge__(self, other):
        return self._binary(other, "int", "bool", B.ge_)

    def __le__(self, other):
        return self._binary(other, "int", "bool", B.le_)

    def __lt__(self, other):
        return ~(self >= other)

    def __gt__(self, other):
        return ~(self <= other)

    def choose(self, yes, no):
        test = expect(self, "bool")
        a = literal(yes)
        return Expr(a.kind, B.ite_(test.node, a.node, expect(no, a.kind).node))

    def length(self):
        return Expr("int", B.b_len(expect(self, "bytes").node))

    def at(self, offset):
        return Expr("int", B.b_at(expect(self, "bytes").node, expect(offset, "int").node))

    def slice(self, offset, count):
        return Expr("bytes", B.b_slice(expect(self, "bytes").node,
                                       expect(offset, "int").node, expect(count, "int").node))


def literal(value):
    if isinstance(value, Expr):
        return value
    if type(value) is bytes:
        return Expr("bytes", B.bytes_lit(value))
    kind = {int: "int", bool: "bool", str: "string"}.get(type(value))
    if not kind:
        raise TypeError(f"Unsupported literal {value!r}")
    return Expr(kind, value)


def expect(value, kind):
    expr = literal(value)
    if expr.kind != kind:
        raise TypeError(f"Expected {kind}, got {expr.kind}")
    return expr


def seq(value):
    if not value_ok(value, "seq32"):
        raise ValueError("Sequence literal outside 32-bit domain")
    return Expr("seq32", B.seq_lit(value))


def _replace(node, arguments):
    if type(node) is not dict:
        return node
    if set(node) == {"parameter"}:
        return arguments[node["parameter"]]
    if set(node) == {"op", "args"}:
        return dict(node, args=[_replace(x, arguments) for x in node["args"]])
    if set(node) in ({"bytes"}, {"seq"}):
        return node
    raise ValueError("Pure helper cannot read implicit state, fields, timers or locals")


class Helper:
    """Build once over symbolic parameters. Calls lower to fresh ordered bindings."""
    def __init__(self, fn, kinds, result):
        self.kinds, self.name = kinds, fn.__name__
        params = [Expr(k, {"parameter": i}) for i, k in enumerate(kinds)]
        self.body = expect(fn(*params), result)
        _replace(self.body.node, [p.node for p in params])

    def instantiate(self, *args):
        nodes = [expect(v, k).node for v, k in zip(args, self.kinds, strict=True)]
        return Expr(self.body.kind, _replace(self.body.node, nodes))


def pure(*kinds, result):
    return lambda fn: Helper(fn, kinds, result)


class Block:
    def __init__(self, schema, event):
        self.schema, self.event = schema, event
        self.actions, self.origins, self.names = [], [], set()

    def field(self, name):
        return Expr(self.schema["events"][self.event]["fields"][name], B.ev(name))

    def var(self, name):
        return Expr(self.schema["variables"][name]["type"], B.var(name))

    def _append(self, action, helper=None):
        frame = inspect.currentframe().f_back.f_back
        while frame.f_back and frame.f_code.co_filename == __file__:
            frame = frame.f_back
        self.origins.append(dict(file=Path(frame.f_code.co_filename).name,
                                 line=frame.f_lineno, helper=helper))
        self.actions.append(action)

    def let(self, name, value, helper=None):
        if type(name) is not str or not name or name in self.names:
            raise ValueError("Bad or duplicate binding name")
        value = literal(value)
        self.names.add(name)
        self._append(B.act_let(name, value.node), helper)
        return Expr(value.kind, B.local(name))

    def call(self, helper, *args):
        checked = [expect(v, k) for v, k in zip(args, helper.kinds, strict=True)]
        def bind(v):
            name = f"$h{len(self.actions)}"
            while name in self.names:
                name += "_"
            return self.let(name, v, helper.name)
        return bind(helper.instantiate(*(bind(v) for v in checked)))

    def set(self, name, value):
        self._append(B.act_set(name, expect(value, self.var(name).kind).node))

    def emit(self, message, **values):
        fields = self.schema["messages"][message]["fields"]
        if fields.keys() != values.keys():
            raise ValueError("Message fields mismatch")
        self._append({"emit": {"message": message, "fields": {
            n: expect(values[n], k).node for n, k in fields.items()}}})

    def rule(self, name, source, target, guard, requirements):
        return B.rule(name, source, target, self.event, expect(guard, "bool").node,
                      deepcopy(self.actions), requirements)


def compile_model(schema, rules):
    """Return a validated model and separate source provenance."""
    model = deepcopy(schema)
    model["transitions"] = []
    origins = {}
    for block, rule in rules:
        if block.event != rule["event"] or block.actions != rule["actions"]:
            raise ValueError("Rule does not match recorded actions")
        model["transitions"].append(deepcopy(rule))
        origins[rule["id"]] = dict(actions=deepcopy(block.origins), requirements={
            k: deepcopy(model["requirements"][k]) for k in rule["requirements"]})
    return validate(model), origins
