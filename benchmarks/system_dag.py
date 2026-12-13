"""Compare generated files and verify the packed system's artifact hashes."""
from pathlib import Path
import sys

from formal_spec_agent.system_codegen import generate_system


def main(models, run):
    name = "tcpip-stack-system.json"
    a = generate_system(models / name, run / "system-tree")
    b = generate_system(run / "model" / name, run / "system-dag")
    if a["outputs"] != b["outputs"]:
        raise ValueError("Generated stack differs")
    for filename in a["outputs"]:
        if (run / "system-tree" / filename).read_bytes() != (run / "system-dag" / filename).read_bytes():
            raise ValueError(filename)
    print(len(a["outputs"]), "identical generated files")
    print("DAG models plus recipe (bytes):",
          sum(p.stat().st_size for p in (run / "model").rglob("*.json")))


if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]))
