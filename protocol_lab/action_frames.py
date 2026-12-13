"""Private action-frame layout shared by the C and Lean 0.7 adapters."""
from .ir import infer


def action_frames(model):
    """Lower local reads to private fields following the original event prefix.

    Input must already be validated. The result is an internal rendering view,
    never a public schema or an input to model hashing.
    """
    if model["ir_version"] != "0.7":
        return model
    events = {n: dict(e, fields=dict(e["fields"])) for n, e in model["events"].items()}
    transitions = []
    slots = {}
    for rule in model["transitions"]:
        event = rule["event"]
        fields = events[event]["fields"]
        names, types, actions = {}, {}, []

        def lower(expr):
            if type(expr) is not dict:
                return expr
            if "local" in expr:
                return {"event": names[expr["local"]]}
            if "op" in expr:
                return dict(expr, args=[lower(x) for x in expr["args"]])
            return expr

        for action in rule["actions"]:
            kind, payload = next(iter(action.items()))
            if kind == "cancel":
                actions.append(action)
                continue
            data = dict(payload)
            for key in ("value", "when", "delay_ms"):
                if key in data:
                    data[key] = lower(data[key])
            if "fields" in data:
                data["fields"] = {k: lower(v) for k, v in data["fields"].items()}
            if kind == "let":
                ty = infer(payload["value"], model, event, types)
                key = (event, len(names), ty)
                if key not in slots:
                    private = f"$local{len(slots)}"
                    while private in fields:
                        private += "_"
                    slots[key] = private
                    fields[private] = ty
                private = slots[key]
                names[data["name"]] = private
                types[data["name"]] = ty
                data.update(slot=list(fields).index(private), type=ty)
            actions.append({kind: data})
        transitions.append(dict(rule, actions=actions))
    return dict(model, events=events, transitions=transitions)
