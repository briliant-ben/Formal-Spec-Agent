"""Typed construction of Protocol IR expressions and ordered action blocks."""
from copy import deepcopy
from dataclasses import dataclass
import inspect
from pathlib import Path

from protocol_lab.ir import infer, value_ok, validate
from protocol_lab.json_dag import compact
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
        index = node["parameter"]
        if type(index) is not int or not 0 <= index < len(arguments):
            raise ValueError("Invalid helper parameter")
        return arguments[index]
    if set(node) == {"op", "args"}:
        return dict(node, args=[_replace(x, arguments) for x in node["args"]])
    if set(node) in ({"bytes"}, {"seq"}):
        return node
    raise ValueError("Pure helper cannot read implicit state, fields, timers or locals")


class Helper:
    """Build once over symbolic parameters. Calls lower to fresh ordered bindings."""
    def __init__(self, fn, kinds, result):
        if any(k not in ("int", "bool", "bytes", "string", "seq32") for k in (*kinds, result)):
            raise ValueError("Unsupported helper type")
        self.kinds, self.name = tuple(kinds), fn.__name__
        self.definition = dict(file=Path(fn.__code__.co_filename).name, line=fn.__code__.co_firstlineno)
        params = [Expr(k, {"parameter": i}) for i, k in enumerate(kinds)]
        self.body = expect(fn(*params), result)
        fields = {str(i): k for i, k in enumerate(kinds)}
        body = _replace(self.body.node, [B.ev(name) for name in fields])
        schema = dict(ir_version="0.7", events={"params": dict(fields=fields)})
        if infer(body, schema, "params") != result:
            raise TypeError("Helper annotation disagrees with its IR expression")

    def instantiate(self, *args):
        nodes = [expect(v, k).node for v, k in zip(args, self.kinds, strict=True)]
        return Expr(self.body.kind, deepcopy(_replace(self.body.node, nodes)))


def pure(*kinds, result):
    return lambda fn: Helper(fn, kinds, result)


class Helpers:
    """Module-local definitions. Calls made through Block capture arguments in order."""
    def __init__(self):
        self._items = {}

    def define(self, *kinds, result):
        def register(fn):
            if fn.__name__ in self._items:
                raise ValueError("Duplicate helper: " + fn.__name__)
            helper = Helper(fn, kinds, result)
            self._items[helper.name] = helper
            return helper
        return register

    def resolve(self, name):
        if name not in self._items:
            raise ValueError("Unknown module helper: " + name)
        return self._items[name]


def _site():
    frame = inspect.currentframe().f_back
    while frame.f_back and frame.f_code.co_filename in (__file__, str(Path(__file__).with_name("layout.py"))):
        frame = frame.f_back
    return dict(file=Path(frame.f_code.co_filename).name, line=frame.f_lineno)


class Block:
    def __init__(self, schema, event, *, helpers=None):
        self.helpers = helpers
        self.rule_sites = {}
        self.schema, self.event = schema, event
        self.actions, self.origins, self.names = [], [], set()

    def field(self, name):
        return Expr(self.schema["events"][self.event]["fields"][name], B.ev(name))

    def var(self, name):
        return Expr(self.schema["variables"][name]["type"], B.var(name))

    def _append(self, action, helper=None):
        self.origins.append(dict(_site(), helper=helper))
        self.actions.append(action)

    def let(self, name, value, helper=None):
        if type(name) is not str or not name or name in self.names:
            raise ValueError("Bad or duplicate binding name")
        value = literal(value)
        self.names.add(name)
        self._append(B.act_let(name, value.node), helper)
        return Expr(value.kind, B.local(name))

    def capture(self, value, helper=None):
        name = f"$h{len(self.actions)}"
        while name in self.names:
            name += "_"
        result = self.let(name, value, helper.name if helper else None)
        if helper:
            self.origins[-1]["definition"] = dict(helper.definition)
        return result

    def fold(self, count, initial, fn):
        """Unroll into let-bound steps. A failed build leaves no partial actions."""
        if type(count) is not int or not 1 <= count <= 256:
            raise ValueError("Fold bound must be in 1..256")
        start, names = len(self.actions), self.names.copy()
        try:
            acc = self.capture(initial)
            for i in range(count):
                acc = self.capture(expect(fn(acc, i), acc.kind))
                self.origins[-1]["iteration"] = i
            return acc
        except Exception:
            del self.actions[start:]
            del self.origins[start:]
            self.names = names
            raise

    def call(self, helper, *args):
        if type(helper) is str and self.helpers is not None:
            helper = self.helpers.resolve(helper)
        if not isinstance(helper, Helper):
            raise TypeError("Expected pure helper or registered name")
        checked = [expect(v, k) for v, k in zip(args, helper.kinds, strict=True)]
        bound = [self.capture(v, helper) for v in checked]
        return self.capture(helper.instantiate(*bound), helper)

    def set(self, name, value):
        self._append(B.act_set(name, expect(value, self.var(name).kind).node))

    def emit(self, message, **values):
        fields = self.schema["messages"][message]["fields"]
        if fields.keys() != values.keys():
            raise ValueError("Message fields mismatch")
        self._append({"emit": {"message": message, "fields": {
            n: expect(values[n], k).node for n, k in fields.items()}}})

    def rule(self, name, source, target, guard, requirements):
        rule = B.rule(name, source, target, self.event, expect(guard, "bool").node,
                      deepcopy(self.actions), requirements)
        self.rule_sites[rule["id"]] = (_site(), deepcopy(rule))
        return rule


def compile_model(schema, rules):
    """Return a validated model and separate source provenance."""
    model = deepcopy(schema)
    model["transitions"] = []
    origins = {}
    for block, rule in rules:
        site, recorded = block.rule_sites.get(rule["id"], (None, None))
        if (block.event != rule["event"] or compact(block.actions) != compact(rule["actions"])
                or compact(recorded) != compact(rule) or len(block.origins) != len(block.actions)):
            raise ValueError("Rule does not match recorded actions")
        model["transitions"].append(deepcopy(rule))
        origins[rule["id"]] = dict(rule=site, actions=deepcopy(block.origins), requirements={
            k: deepcopy(model["requirements"][k]) for k in rule["requirements"]})
    from .semantic import digest
    revision = digest(validate(model))
    for entry in origins.values():
        entry["revision"] = revision
    return model, origins
