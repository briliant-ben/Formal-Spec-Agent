"""Compare all ordered expression roots on one synthetic context per module."""
import json
from pathlib import Path
import sys

from protocol_lab.ir import Machine, evaluate, load, value_ok
from protocol_lab.typed_dag import compile_graph


def check(model):
    graph = compile_graph(model)
    machine = Machine(model)
    defaults = dict(int=0, bool=False, seq32=0, string="", bytes=[])
    bindings = {}
    for i, root in enumerate(graph.roots):
        expr = model
        for key in root.path:
            expr = expr[key]
        event = None
        if root.event is not None:
            schema = model["events"][root.event]["fields"]
            event = dict(name=root.event, fields={k: defaults[t] for k, t in schema.items()})
        if root.path[-1] == "guard":
            bindings = {}
        expected = evaluate(expr, machine, event, bindings)
        actual = graph.evaluate(i, machine, event, bindings)
        if not value_ok(actual, graph.nodes[root.node].kind) or actual != expected:
            raise ValueError((model["protocol"], root.path, expected, actual))
        if root.path[0] == "transitions" and root.path[2:3] == ("actions",) and root.path[4] == "let":
            action = model["transitions"][root.path[1]]["actions"][root.path[3]]
            bindings[action["let"]["name"]] = expected
    return len(graph.roots)


if __name__ == "__main__":
    path = Path(sys.argv[1])
    modules = json.loads(path.read_text())["modules"]
    count = sum(check(load(path.parent / cfg["model"])) for cfg in modules.values())
    print(len(modules), "modules", count, "expression roots checked")
