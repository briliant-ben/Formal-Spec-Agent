"""Load the checkout example while testing the installed framework."""
from pathlib import Path
from runpy import run_path

_example = run_path(str(Path(__file__).resolve().parents[1] / "benchmarks" / "hir_packet.py"))
build = _example["build"]
cases = _example["cases"]
