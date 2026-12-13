"""Measure cold-process loading of a set of models, retaining all decoded trees."""
import json
from pathlib import Path
import resource
import sys
from time import perf_counter

from protocol_lab.ir import load


def main(directory):
    recipe = json.loads((directory / "tcpip-stack-system.json").read_text())
    start = perf_counter()
    models = [load(directory / c["model"]) for c in recipe["modules"].values()]
    print(directory, len(models), round(perf_counter() - start, 3), "s",
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss, "peak RSS (KiB on Linux)")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
