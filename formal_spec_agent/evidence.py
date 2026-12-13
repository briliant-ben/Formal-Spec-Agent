"""Domain-separated identities for newly generated native and Lean evidence."""
import hashlib
import json
from pathlib import Path
import platform
import sys

ROOT = Path(__file__).resolve().parent.parent
COMMON = ("protocol_lab/ir.py", "protocol_lab/action_frames.py", "protocol_lab/json_dag.py",
          "protocol_lab/model_identity.py", "protocol_lab/typed_dag.py", "formal_spec_agent/evidence.py")
NATIVE = COMMON + ("formal_spec_agent/codegen_lib.py", "formal_spec_agent/codegen_lib_runtime.h",
                   "protocol_lab/codegen/__init__.py")
PROOF = COMMON + tuple("formal_spec_agent/" + name for name in (
    "lean_backend.py", "lean_typed.py", "lean_machine.py", "lean_locals.py",
    "lean_examples07.py", "lean_timed07.py", "lean_batch.py", "semantic.py", "lean/lean-toolchain"))


def file_hash(path):
    with Path(path).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def identity(domain, data):
    value = json.dumps([domain, data], separators=(",", ":"), ensure_ascii=True,
                       allow_nan=False, sort_keys=True).encode()
    return hashlib.sha256(value).hexdigest()


def ordered_hash(value):
    return hashlib.sha256(json.dumps(value, separators=(",", ":"), ensure_ascii=True,
                                     allow_nan=False).encode()).hexdigest()


def dependencies(names):
    return {name: file_hash(ROOT / name) for name in names}


def proof_inputs(model, cases, lean, version, modules, generated, flags):
    return dict(schema="fsa-example-inputs-v1", model=ordered_hash(model), cases=ordered_hash(cases),
                ir=model["ir_version"], semantics=model["semantics"],
                adapters=dependencies(PROOF), python=platform.python_version(),
                python_executable=file_hash(sys.executable), lean=version,
                lean_executable=file_hash(lean), flags=list(flags),
                modules=dependencies(["formal_spec_agent/lean/" + m + ".lean" for m in modules]),
                generated=hashlib.sha256(generated.encode()).hexdigest())


def proof_hash(inputs):
    return identity("fsa-example-inputs-v1", inputs)
