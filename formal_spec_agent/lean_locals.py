"""Lean source for one selected IR 0.7 action list, after guard selection."""
from protocol_lab.typed_dag import _project
from protocol_lab.ir import validate
from .lean_typed import KINDS, View


def action_source(model, rule_id):
    validate(model)
    if model["ir_version"] != "0.7":
        raise ValueError("Expected IR 0.7")
    return _render(_project(model), rule_id)


def action_sources(model):
    validate(model)
    if model["ir_version"] != "0.7":
        raise ValueError("Expected IR 0.7")
    projection = _project(model)
    for rule in projection.model["transitions"]:
        yield _render(projection, rule["id"])


class GraphView(View):
    """Translate each shared node once, checking the Lean expression kind."""
    @classmethod
    def from_model(cls, model):
        return cls(_project(validate(model)))

    def build(self):
        if self.projection.model["ir_version"] == "0.7":
            raise ValueError("IR 0.7 needs the timed instruction adapter")
        return super().build()

    def __init__(self, projection):
        model = projection.model
        if model["ir_version"] == "0.7":
            # The old expression vocabulary can represent frame slots. Only
            # the instruction adapter can interpret an ordered local action.
            model = dict(model, ir_version="0.6", transitions=[])
        super().__init__(model)
        self.projection = projection
        self.compiled = {}

    def expr(self, e, event=None, depth=0):
        index = self.projection.indices.get(id(e))
        if index is None:
            return super().expr(e, event, depth)
        if index not in self.compiled:
            number = super().expr(e, event, depth)
            if self.nodes[number][1] != self.projection.graph.nodes[index].kind:
                raise ValueError("Lean and DAG result kinds differ")
            self.compiled[index] = number
        return self.compiled[index]


def _render(projection, rule_id):
    model = projection.model
    rule = next((r for r in model["transitions"] if r["id"] == rule_id), None)
    if rule is None:
        raise ValueError("Unknown rule")
    view = GraphView(projection)
    view.timers = sorted(model["timers"])
    code = instructions(model, rule, view)
    source = view.source().replace("import TypedIR", "import LocalActions", 1)
    return (source + "\nopen FormalSpecAgent.LocalActions FormalSpecAgent.TypedMachine\n"
            + "def code : List Instruction := [\n  " + code + "]\nend Approved\n")


def instructions(model, rule, view):
    timers = view.timers
    messages = list(model["messages"])

    def expr(value):
        return "e" + str(view.expr(value, rule["event"]))

    def instruction(action):
        kind, data = next(iter(action.items()))
        if kind == "let":
            return f'.bind .{KINDS[data["type"]]} {data["slot"]} {expr(data["value"])}'
        if kind == "set":
            name = data["var"]
            ty = KINDS[model["variables"][name]["type"]]
            body = f'.assign .{ty} {view.variables.index(name)} {expr(data["value"])}'
        elif kind in ("emit", "emit_if"):
            name = data["message"]
            schema = model["messages"][name]["fields"]
            items = [f"⟨{list(schema).index(k)}, .{KINDS[schema[k]]}, {expr(v)}⟩"
                     for k, v in data["fields"].items()]
            body = f'.emit {messages.index(name)} [{", ".join(items)}]'
        elif kind in ("arm", "arm_if"):
            body = f'.arm {timers.index(data["timer"])} {expr(data["delay_ms"])}'
        elif kind in ("cancel", "cancel_if"):
            timer = data if kind == "cancel" else data["timer"]
            body = f".cancel {timers.index(timer)}"
        else:
            raise ValueError(kind)
        prefix = ".whenTrue " + expr(data["when"]) if kind.endswith("_if") else ".step"
        return f"{prefix} ({body})"

    return ",\n  ".join(map(instruction, rule["actions"]))
