"""Compare per-module C and Lean output digests between two checkouts."""
import argparse
import hashlib
import json
from pathlib import Path
from time import perf_counter

from formal_spec_agent.codegen_lib import render
from formal_spec_agent.lean_typed import View
from protocol_lab.ir import load


def measure(path, baseline):
    model = load(path)
    start = perf_counter()
    header, source, _ = render(model)
    native = perf_counter() - start
    start = perf_counter()
    if baseline:
        view = View(model)
        stats = {}
    else:
        from formal_spec_agent.lean_locals import GraphView
        from protocol_lab.typed_dag import _project
        projection = _project(model)
        view = GraphView(projection)
        graph = projection.graph
        stats = dict(nodes=len(graph.nodes), occurrences=graph.occurrences, roots=len(graph.roots))
    lean = view.build().source()
    elapsed = perf_counter() - start
    hashes = {name: hashlib.sha256(text.encode()).hexdigest()
              for name, text in [("header", header), ("source", source), ("lean", lean)]}
    return dict(c_seconds=native, lean_seconds=elapsed, hashes=hashes, **stats)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("system", type=Path)
    parser.add_argument("output", type=Path)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--baseline", action="store_true")
    modes.add_argument("--compare", type=Path)
    args = parser.parse_args()
    config = json.loads(args.system.read_text())
    rows = {name: measure(args.system.parent / module["model"], args.baseline)
            for name, module in config["modules"].items()}
    with args.output.open("x") as f:
        json.dump(rows, f, indent=2)
    if args.compare:
        old = json.loads(args.compare.read_text())
        if not rows or rows.keys() != old.keys():
            raise ValueError("Different module sets")
        for name, row in rows.items():
            if row["hashes"] != old[name]["hashes"]:
                raise ValueError("Generated output changed for " + name)
    print(len(rows), "modules", {k: round(sum(v[k] for v in rows.values()), 4)
                                for k in rows[next(iter(rows))] if k != "hashes"})


if __name__ == "__main__":
    main()
