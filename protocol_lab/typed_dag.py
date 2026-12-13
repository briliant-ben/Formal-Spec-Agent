"""Immutable expression arena for ordered IR 0.6/0.7.

Node numbers are local to one compilation. Backends receive a private projection
with shared dictionaries for compatibility. No dictionary enters the arena.
"""
from dataclasses import dataclass
from . import ir
from .action_frames import action_frames


@dataclass(frozen=True, slots=True)
class Node:
    tag: str
    kind: str
    value: str | int | bool | tuple | None
    children: tuple[int, ...] = ()
    scope: str | None = None


@dataclass(frozen=True, slots=True)
class Root:
    path: tuple
    node: int
    event: str | None


@dataclass(frozen=True, slots=True)
class Graph:
    nodes: tuple[Node, ...]
    roots: tuple[Root, ...]
    occurrences: int

    def evaluate(self, root, machine, event=None, bindings=None):
        """Use a fresh value cache per root, never across an assignment or command."""
        if type(root) is not int or not 0 <= root < len(self.roots):
            raise ValueError("Unknown root")
        entry = self.roots[root]
        if entry.event is not None and (event is None or event.get("name") != entry.event):
            raise ValueError("Wrong event for expression")
        cache = {}

        def visit(index):
            if index in cache:
                return cache[index]
            node = self.nodes[index]
            if node.tag == "op":
                result = ir.evaluate_operator(node.value, node.children, machine, visit)
            else:
                value = list(node.value) if node.tag == "bytes" else node.value
                leaf = value if node.tag == "literal" else {node.tag: value}
                result = ir.evaluate(leaf, machine, event, bindings)
            cache[index] = result
            return result

        result = visit(entry.node)
        return result.copy() if isinstance(result, list) else result


class Projection:
    """Ephemeral backend view. Object IDs are valid only while the view owns its nodes."""
    def __init__(self, graph, model, expressions):
        self.graph = graph
        self.model = model
        self._expressions = expressions
        self.indices = {id(expr): i for i, expr in enumerate(expressions) if type(expr) is dict}

    def kind(self, expr, model, event=None):
        index = self.indices.get(id(expr))
        if index is not None:
            return self.graph.nodes[index].kind
        # Backends also construct synthetic expressions during optimization.
        return ir.infer(expr, model, event)


def compile_graph(model):
    ir.validate(model)
    return _project(model).graph


def _project(model, *, separate_roots=False):
    """Internal entry after model validation. Preserve declaration and field order."""
    if model["ir_version"] not in ("0.6", "0.7"):
        raise ValueError("Typed DAG requires IR 0.6 or 0.7")
    framed = action_frames(model)
    nodes, roots, expressions, indices = [], [], [], {}
    occurrences = 0
    event = owner = None
    private = {}

    def intern(expr, depth=0):
        nonlocal occurrences
        if depth > 128:
            raise ValueError("Typed DAG depth limit exceeded")
        occurrences += 1
        if type(expr) is dict and "op" in expr:
            args = expr["args"]
            children = tuple(intern(x, depth + 1) for x in args)
            key = ("op", expr["op"], children)
            if key in indices:
                return indices[key]
            kind = ir.infer_operator(expr["op"], args, [nodes[i].kind for i in children], framed)
            node = Node("op", kind, expr["op"], children)
            value = {"op": expr["op"], "args": [expressions[i] for i in children]}
        else:
            if type(expr) is dict:
                tag, payload = next(iter(expr.items()))
                if tag == "bytes":
                    payload = tuple(payload)
            else:
                tag, payload = "literal", expr
            scope = None
            if tag == "event":
                scope = event
                if payload in private:
                    tag, payload, scope = "local", private[payload], owner
            # Python equates True and 1. Their literal types must stay distinct.
            key = (tag, type(payload), payload, scope)
            if key in indices:
                return indices[key]
            kind = ir.infer(expr, framed, event)
            node = Node(tag, kind, payload, scope=scope)
            if tag == "bytes":
                value = {"bytes": list(payload)}
            else:
                value = dict(expr) if type(expr) is dict else expr
        if len(nodes) >= 100_000:
            raise ValueError("Typed DAG node limit exceeded")
        index = len(nodes)
        indices[key] = index
        nodes.append(node)
        expressions.append(value)
        return index

    def root(path, expr):
        index = intern(expr)
        roots.append(Root(path, index, event))
        value = expressions[index]
        if separate_roots and type(value) is dict:
            # C template clustering tracks occurrences independently of syntax.
            value = value.copy()
            root_ids[id(value)] = index
        return value

    root_ids = {}
    rules = []
    for i, rule in enumerate(framed["transitions"]):
        event, owner = rule["event"], rule["id"]
        fields = list(framed["events"][event]["fields"])
        private = {}
        base = ("transitions", i)
        guard = root(base + ("guard",), rule["guard"])
        actions = []
        for j, action in enumerate(rule["actions"]):
            tag, data = next(iter(action.items()))
            if tag == "cancel":
                actions.append(action)
                continue
            path = base + ("actions", j, tag)
            item = dict(data)
            for name in ("when", "value", "delay_ms"):
                if name in data:
                    item[name] = root(path + (name,), data[name])
            if "fields" in data:
                item["fields"] = {k: root(path + ("fields", k), v) for k, v in data["fields"].items()}
            if tag == "let":
                private[fields[data["slot"]]] = data["name"]
            actions.append({tag: item})
        rules.append(dict(rule, guard=guard, actions=actions))
    event = owner = None
    private = {}
    invariants = [dict(inv, **{"assert": root(("invariants", i, "assert"), inv["assert"])})
                  for i, inv in enumerate(framed["invariants"])]
    graph = Graph(tuple(nodes), tuple(roots), occurrences)
    projection = Projection(graph, dict(framed, transitions=rules, invariants=invariants), expressions)
    projection.indices.update(root_ids)
    return projection
