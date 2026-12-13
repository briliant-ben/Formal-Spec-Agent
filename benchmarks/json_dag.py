"""Run from the checkout with python -m benchmarks.json_dag MODEL_DIR NEW_DIR."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
from time import perf_counter

from formal_spec_agent.codegen_lib import generate_lib
from protocol_lab.ir import load
from protocol_lab.json_dag import encode, compact
from protocol_lab.model_identity import model_hash


def timed(function, *args, **kwargs):
    start = perf_counter()
    result = function(*args, **kwargs)
    return result, round(perf_counter() - start, 6)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(src, dst, config, out):
    original, tree_load = timed(load, src)
    dst.parent.mkdir(parents=True, exist_ok=True)
    dst.write_text(compact(encode(original)) + "\n")
    restored, dag_load = timed(load, dst)
    if (compact(original) != compact(restored) or model_hash(original) != model_hash(restored)
            or compact(encode(restored)) + "\n" != dst.read_text()):
        raise ValueError(f"Round trip mismatch: {src}")
    prefix = config["prefix"]
    options = {k: config[k] for k in ("prefix", "arena_cap", "byte_cap", "byte_var_caps") if k in config}
    a, b = out / "tree" / prefix, out / "dag" / prefix
    first, tree_c = timed(generate_lib, src, a, **options)
    second, dag_c = timed(generate_lib, dst, b, **options)
    if first["outputs"] != second["outputs"]:
        raise ValueError(f"C output mismatch: {src}")
    for name in first["outputs"]:
        if (a / name).read_bytes() != (b / name).read_bytes():
            raise ValueError(name)
    # Compile once because both C inputs and headers are identical.
    subprocess.run(["cc", "-std=c99", "-Os", "-c", prefix + ".c", "-o", "model.o"],
                   cwd=a, check=True)
    sizes = subprocess.check_output(["size", "model.o"], cwd=a, text=True).splitlines()[1].split()
    return dict(tree_bytes=src.stat().st_size, compact_bytes=len(compact(original)),
                dag_bytes=dst.stat().st_size, tree_load_s=tree_load, dag_load_s=dag_load,
                tree_codegen_s=tree_c, dag_codegen_s=dag_c, tree_sha256=digest(src),
                dag_sha256=digest(dst), model_hash=model_hash(original), outputs=first["outputs"],
                **dict(zip(("text", "data", "bss"), map(int, sizes[:3]))))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("models", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    out = args.out
    out.mkdir()
    recipe = args.models / "tcpip-stack-system.json"
    system = json.loads(recipe.read_text())
    rows = {}
    for name, config in system["modules"].items():
        path = Path(config["model"])
        if path.is_absolute() or ".." in path.parts:
            raise ValueError(path)
        dst = out / "model" / path
        rows[name] = check(args.models / path, dst, config, out)
        config["sha256"] = digest(dst)
        print(name, rows[name]["dag_bytes"], flush=True)
    (out / "model" / recipe.name).write_text(compact(system) + "\n")
    totals = {k: round(sum(row[k] for row in rows.values()), 6)
              for k in next(iter(rows.values())) if k.endswith(("_s", "_bytes"))
              or k in ("text", "data", "bss")}
    print(totals)
    (out / "report.json").write_text(json.dumps(dict(modules=rows, totals=totals), indent=2) + "\n")


if __name__ == "__main__":
    main()
