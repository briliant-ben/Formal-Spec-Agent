"""Build a fresh mixed 0.6/0.7 system from the trusted stack fixture."""
import hashlib
import json
from pathlib import Path
import sys

from formal_spec_agent.system_codegen import generate_system
from protocol_lab.ir import load
from protocol_lab.json_dag import encode, compact
from protocol_lab.promote import promote

SCRATCH = {"ipv4_reass": ["_hit"], "ipv6_reass": ["_hit"],
           "tcp_connection": ["_ca_bump", "_rx_hit", "_tx_acked"]}


def build(source, project):
    root = project / "model"
    root.mkdir()
    recipe = "tcpip-stack-system.json"
    system = json.loads((source / recipe).read_text())
    for name, cfg in system["modules"].items():
        rel = Path(cfg["model"])
        if rel.is_absolute() or ".." in rel.parts:
            raise ValueError(rel)
        model = load(source / rel)
        if name in SCRATCH:
            for var in SCRATCH[name]:
                if json.dumps(var) in json.dumps(system):
                    raise ValueError(f"Check external reference to {var}")
            model = promote(model, SCRATCH[name])
        path = root / rel
        path.parent.mkdir(exist_ok=True)
        path.write_text(compact(encode(model)) + "\n")
        cfg["sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
    (root / recipe).write_text(compact(system) + "\n")
    manifest = generate_system(root / recipe, project / "code/generated/stack")
    print(len(manifest["modules"]), "modules", len(manifest["outputs"]), "outputs")


if __name__ == "__main__":
    build(Path(sys.argv[1]), Path(sys.argv[2]))
