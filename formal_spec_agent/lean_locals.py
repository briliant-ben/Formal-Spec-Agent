"""Lean source for one selected IR 0.7 action list, after guard selection."""
from protocol_lab.action_frames import action_frames
from protocol_lab.ir import validate
from .lean_typed import KINDS, View


def action_source(model, rule_id):
    validate(model)
    if model["ir_version"] != "0.7":
        raise ValueError("Expected IR 0.7")
    return _render(action_frames(model), rule_id)


def action_sources(model):
    validate(model)
    if model["ir_version"] != "0.7":
        raise ValueError("Expected IR 0.7")
    lowered = action_frames(model)
    for rule in lowered["transitions"]:
        yield _render(lowered, rule["id"])


def _render(model, rule_id):
    rule = next((r for r in model["transitions"] if r["id"] == rule_id), None)
    if rule is None:
        raise ValueError("Unknown rule")
    # Only the pure expression vocabulary is shared with 0.6. The old
    # machine adapter must never receive the new instruction stream.
    view = View(dict(model, ir_version="0.6", transitions=[]))
    timers = sorted(model["timers"])
    view.timers = timers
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

    code = ",\n  ".join(map(instruction, rule["actions"]))
    source = view.source().replace("import TypedIR", "import LocalActions", 1)
    return (source + "\nopen FormalSpecAgent.LocalActions FormalSpecAgent.TypedMachine\n"
            + "def code : List Instruction := [\n  " + code + "]\nend Approved\n")
