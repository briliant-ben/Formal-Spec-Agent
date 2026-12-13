"""Explicit scratch-state promotion for ordered 0.6 transitions."""
from copy import deepcopy

from .ir import ModelError, validate


def promote(model, variables):
    """Require all reads to be dominated by a write in the same transition.

    Caller must check external observers (including system routes) separately.
    The original model and persistent initial state are never mutated.
    """
    validate(model)
    selected = set(variables)
    if model["ir_version"] != "0.6" or not selected <= model["variables"].keys():
        raise ModelError("Expected declared IR 0.6 scratch variables")
    result = deepcopy(model)
    result["ir_version"] = "0.7"
    for name in selected:
        del result["variables"][name]
    for rule in result["transitions"]:
        live = {}

        def rewrite(expr):
            if type(expr) is dict:
                if "var" in expr and expr["var"] in selected:
                    name = expr["var"]
                    if name not in live:
                        raise ModelError(f"{rule['id']} reads persistent {name} before binding")
                    return {"local": live[name]}
                if "args" in expr:
                    return dict(expr, args=[rewrite(x) for x in expr["args"]])
            return expr

        actions = []
        for index, action in enumerate(rule["actions"]):
            kind, value = next(iter(action.items()))
            if kind == "cancel":
                actions.append(action)
                continue
            data = dict(value)
            for key in ("value", "when", "delay_ms"):
                if key in data:
                    data[key] = rewrite(data[key])
            if "fields" in data:
                data["fields"] = {k: rewrite(v) for k, v in data["fields"].items()}
            if kind == "set" and data["var"] in selected:
                name = data["var"]
                live[name] = f"{name}.{index}"
                actions.append({"let": {"name": live[name], "value": data["value"]}})
            else:
                actions.append({kind: data})
        rule["actions"] = actions
    # Remaining guard and invariant reads of deleted state must be rejected.
    return validate(result)
