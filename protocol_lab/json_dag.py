"""Ordered JSON expression DAG for complete Protocol IR models.

References share syntax only. Decoding produces independent trees for the
existing validator, interpreter, code generators and overlay editor.
"""
import argparse
import json
from pathlib import Path

ENCODING = "json-dag-v1"
MAX_POOL = 100_000
MAX_DEPTH = 128
MAX_VALUES = 2_000_000
MAX_BYTES = 64 * 1024 * 1024


def compact(value):
    # Declaration order is significant for positional C interfaces.
    return json.dumps(value, separators=(",", ":"), allow_nan=False)


def operation(value):
    return (type(value) is dict and set(value) == {"op", "args"}
            and type(value["op"]) is str and type(value["args"]) is list)


def encode(model):
    pool, indices = [], {}

    def intern(value):
        if isinstance(value, list):
            return [intern(v) for v in value]
        if not isinstance(value, dict):
            return value
        if set(value) == {"$ref"}:
            raise ValueError("Reserved DAG reference shape")
        node = {k: intern(v) for k, v in value.items()}
        if not operation(node):
            return node
        key = compact(node)
        if key not in indices:
            indices[key] = len(pool)
            pool.append(node)
        return {"$ref": indices[key]}

    root = intern(model)
    document = {"encoding": ENCODING, "expressions": pool, "model": root}
    _check(document)
    return document


def _check(document):
    if (type(document) is not dict or document.get("encoding") != ENCODING
            or set(document) != {"encoding", "expressions", "model"}):
        raise ValueError("Invalid DAG envelope")
    pool, root = document["expressions"], document["model"]
    if type(pool) is not list or len(pool) > MAX_POOL:
        raise ValueError("Invalid DAG pool size")
    if type(root) is not dict or "extends" in root or "ir_version" not in root:
        raise ValueError("DAG requires a complete model")
    costs = []
    used = set()

    def measure(value, depth=1):
        if depth > MAX_DEPTH:
            raise ValueError("DAG nesting exceeds limit")
        if type(value) is dict and set(value) == {"$ref"}:
            index = value["$ref"]
            if type(index) is not int or not 0 <= index < len(costs):
                raise ValueError("Invalid or forward DAG reference")
            used.add(index)
            return costs[index]
        if type(value) not in (list, dict):
            return 1, len(compact(value)), 1
        count, size, height = 1, 2 + max(0, len(value) - 1), 1
        children = value
        if type(value) is dict:
            size += sum(len(compact(k)) + 1 for k in value)
            children = value.values()
        for child in children:
            n, b, h = measure(child, depth + 1)
            count += n
            size += b
            height = max(height, h + 1)
            if count > MAX_VALUES or size > MAX_BYTES or height > MAX_DEPTH:
                raise ValueError("DAG expansion exceeds limit")
        return count, size, height

    for node in pool:
        if not operation(node):
            raise ValueError("Expected DAG operation")
        costs.append(measure(node))
    measure(root)
    if len(used) != len(pool):
        raise ValueError("Unused DAG expression")


def decode(document):
    _check(document)
    pool = document["expressions"]

    def expand(value):
        if type(value) is list:
            return [expand(v) for v in value]
        if type(value) is dict:
            if set(value) == {"$ref"}:
                return expand(pool[value["$ref"]])
            return {k: expand(v) for k, v in value.items()}
        return value

    return expand(document["model"])


def main():
    from .ir import load
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("pack", "unpack"))
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    model = load(args.source)
    data = compact(encode(model)) if args.mode == "pack" else json.dumps(model, indent=2)
    with args.output.open("x", encoding="utf-8") as stream:
        stream.write(data + "\n")


if __name__ == "__main__":
    main()
