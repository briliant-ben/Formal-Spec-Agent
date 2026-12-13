"""Check concrete system routes against the loaded module signatures."""
from copy import deepcopy
from protocol_lab.ir import value_ok


def check_interfaces(recipe, models):
    """Return a private positional recipe. Named arguments follow destination order."""
    result = deepcopy(recipe)
    outputs = set(result.get("host_outputs", []))

    def check(ok, path, reason):
        if not ok:
            raise ValueError(f"{path}: {reason}")

    def lookup(table, key, path):
        check(type(key) is str and key in table, path, f"unknown name {key!r}")
        return table[key]

    def destination(step, path):
        target = lookup(models, step.get("target"), path)
        event = lookup(target["events"], step.get("event"), path)
        check(event["origin"] != "timer", path, "cannot inject timer event")
        return target, event["fields"]

    def signature(path, schema, kinds):
        check(len(schema) == len(kinds), path, f"expected {len(schema)} arguments, got {len(kinds)}")
        for i, ((name, ty), actual) in enumerate(zip(schema.items(), kinds)):
            check(ty == actual, path, f"argument {i} ({name}) expects {ty}, got {actual}")

    def visit(route, path, src, fields):
        check(type(route) is dict, path, "expected route object")
        mode = route.get("kind")
        matches = ("match", "upsert", "fork_from_match")

        def argument(arg):
            check(type(arg) is dict and len(arg) == 1, path, f"ambiguous argument {arg!r}")
            key, value = next(iter(arg.items()))
            if key == "from_field":
                return lookup(fields, value, path)
            if key == "from_source_var":
                ty = lookup(src["variables"], value, path)["type"]
                check(ty != "string", path, "source string variables lack a portable string ID")
                return ty
            if key == "from_source_slot":
                check(value is True, path, "expected true for source slot")
                return "int"
            if key == "string_id":
                check(type(value) is int and 0 <= value < 2**63, path, "invalid string ID")
                return "string"
            check(key in ("bool", "int", "bytes", "seq32") and value_ok(value, key),
                  path, f"invalid {key} literal")
            if key == "int":
                check(-2**63 <= value < 2**63, path, "integer outside signed 64-bit range")
            return key

        for w in route.get("when_field_eq", []):
            ty = lookup(fields, w.get("field"), path)
            if ty == "bytes":
                n = w.get("bytes_len")
                check(set(w) == {"field", "bytes_len"} and type(n) is int and 0 <= n <= 65535,
                      path, "expected byte length condition")
            else:
                check(ty in ("int", "bool") and set(w) == {"field", ty}
                      and argument({ty: w[ty]}) == ty, path, f"condition expects {ty}")
        if mode == "host_out":
            check(route.get("out_id") in outputs, path, "unknown host output")
            for arg in route.get("fields", []):
                argument(arg)
        elif mode == "lookup_chain":
            for i, attempt in enumerate(route.get("attempts", [])):
                sub = f"{path}.attempts[{i}]"
                check(attempt.get("kind") in matches and "on_miss" not in attempt,
                      sub, "invalid lookup attempt")
                visit(attempt, sub, src, fields)
        else:
            check(mode in (*matches, "singleton", "slot_index"), path, f"unknown route {mode}")
            target, schema = destination(route, path)
            label = f"{path} -> {route['target']}.{route['event']}"
            args = route.get("args", [])
            if type(args) is dict:
                check(args.keys() == schema.keys(), label, f"expected named fields {list(schema)}")
                args = route["args"] = [args[name] for name in schema]
            check(type(args) is list, label, "expected argument list or named fields")
            signature(label, schema, [argument(a) for a in args])
            if mode == "slot_index":
                check(argument(route.get("slot")) == "int", path, "slot must be int")
            variables = target["variables"]
            for mv in route.get("match_vars", []):
                ty = lookup(variables, mv.get("var"), path)["type"]
                arg = {k: v for k, v in mv.items() if k in ("int", "bool", "from_field")}
                check(argument(arg) == ty, label, f"match {mv['var']} expects {ty}")
            for key in ("parent_slot_var", "backlog_var"):
                if route.get(key):
                    check(lookup(variables, route[key], path)["type"] == "int", path, key + " must be int")
            for name in route.get("copy_vars", []):
                lookup(variables, name, path)
            for key in ("in_states", "not_in_states", "backlog_states"):
                for state in route.get(key, []):
                    check(state in target["states"], path, f"unknown {key} state {state}")
        if route.get("on_miss") is not None:
            check(mode in (*matches, "lookup_chain"), path, "unexpected fallback")
            visit(route["on_miss"], path + ".on_miss", src, fields)

    for name, routes in result.get("routes", {}).items():
        check(routes != [], name, "empty route list")
        mid, _, message = name.partition(".")
        src = lookup(models, mid, name)
        fields = lookup(src["messages"], message, name)["fields"]
        for i, route in enumerate(routes if isinstance(routes, list) else [routes]):
            visit(route, f"{name}[{i}]", src, fields)
    hooks = result.get("architecture_hooks") or {}
    for key, event in hooks.items():
        if key.endswith("_ev") and event:
            label = "architecture_hooks." + key
            target = hooks.get(key.partition("_")[0])
            _, schema = destination(dict(target=target, event=event), label)
            signature(label, schema, [])
    for entry in result.get("entrypoints", []):
        label = f"entrypoint {entry['name']}"
        _, schema = destination(entry, label)
        signature(label, schema, [p["type"] for p in entry.get("params", [])])
    return result
