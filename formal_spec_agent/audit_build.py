"""Reproducible audit build for a standalone IR C99 library object."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from .codegen_lib import generate_lib
from .evidence import file_hash, identity


def build(model, out, *, cc="cc", fast=False, config=None):
    compiler = shutil.which(cc)
    if not compiler:
        raise ValueError("No C compiler")
    compiler = str(Path(compiler).resolve())
    out = Path(out).resolve()
    out.mkdir()
    lib = out / "lib"
    header = Path(config).resolve() if config else None
    header_hash = file_hash(header) if header else None
    generated = generate_lib(model, lib, prefix="audited", fast_dispatch=fast,
                             config_header="user_config.h" if header else None)
    if header:
        shutil.copyfile(header, lib / "user_config.h")
        if file_hash(lib / "user_config.h") != header_hash:
            raise ValueError("Configuration changed during copy")
    flags = ["-std=c99", "-Os", "-Wall", "-Wextra", "-Werror"]
    preprocess = [*flags, "-E", "-P"]
    if header:
        preprocess.extend(["-iquote", str(header.parent)])
    if not fast:
        preprocess.append("-DFSA_STRICT=1")
    preprocess.extend(["audited.c", "-o", "audited.i"])
    compile_flags = [*flags, "-c", "audited.i", "-o", "audited.o"]
    env = dict(PATH=os.defpath, LC_ALL="C", SOURCE_DATE_EPOCH="0")
    compiler_hash = file_hash(compiler)
    version = subprocess.check_output([compiler, "--version"], text=True, env=env)
    target = subprocess.check_output([compiler, "-dumpmachine"], text=True, env=env).strip()
    subprocess.run([compiler, *preprocess], cwd=lib, env=env, check=True, timeout=120)
    unit_hash = file_hash(lib / "audited.i")
    subprocess.run([compiler, *compile_flags], cwd=lib, env=env, check=True, timeout=120)
    if (file_hash(compiler) != compiler_hash or file_hash(lib / "audited.i") != unit_hash
            or any(file_hash(lib / k) != v for k, v in generated["outputs"].items())
            or any(file_hash(k) != v for k, v in generated["inputs"].items())
            or (header and header_hash != file_hash(header))):
        raise ValueError("Build input changed")
    inputs = dict(schema="fsa-library-build-v1", generation=generated["generation_input_sha256"],
                  config=header_hash, generated=generated["outputs"], compiler=compiler_hash,
                  version=version, target=target, preprocess=preprocess, compile=compile_flags,
                  preprocessed=unit_hash, environment=env, driver=file_hash(__file__))
    report = dict(inputs=inputs, build_input_sha256=identity("library-build", inputs),
                  object_sha256=file_hash(lib / "audited.o"))
    report["receipt_sha256"] = identity("library-receipt", report)
    (out / "build.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


def recheck(model, previous, pin, **options):
    previous = Path(previous)
    report = json.loads((previous / "build.json").read_text())
    if report.pop("receipt_sha256") != pin or identity("library-receipt", report) != pin:
        raise ValueError("Invalid build receipt")
    for name, expected in {"audited.o": report["object_sha256"],
                           "audited.i": report["inputs"]["preprocessed"],
                           **report["inputs"]["generated"]}.items():
        if file_hash(previous / "lib" / name) != expected:
            raise ValueError("Modified build artifact: " + name)
    with tempfile.TemporaryDirectory() as tmp:
        fresh = build(model, Path(tmp) / "fresh", **options)
    if fresh["receipt_sha256"] != pin:
        raise ValueError("Fresh build differs")
    return fresh


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model", type=Path)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--config", type=Path)
    parser.add_argument("--fast", action="store_true")
    parser.add_argument("--recheck", metavar="RECEIPT_SHA256")
    options = parser.parse_args()
    kwargs = dict(cc=options.cc, config=options.config, fast=options.fast)
    if options.recheck:
        report = recheck(options.model, options.directory, options.recheck, **kwargs)
    else:
        report = build(options.model, options.directory, **kwargs)
    print(report["receipt_sha256"])
