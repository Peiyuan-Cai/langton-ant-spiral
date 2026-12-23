"""Check that Python and Lean notice one moved mark, even with the correct count.

Run after 'lake build EastSeed' in lean/. Both tests use disposable copies.
"""

from pathlib import Path
from shutil import copyfile
from subprocess import PIPE, STDOUT, run
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
FILES = (
    "rectangles/east/board.txt",
    "rectangles/east/seed.json",
    "rectangles/east/replay.py",
    "lean/EastGrid.lean",
    "lean/EastSeed/Input.lean",
    "lean/Corner/Record.lean",
)


def check(command, *, reject=None):
    result = run(command, cwd=ROOT / "lean", stdout=PIPE, stderr=STDOUT, text=True)
    if reject is None:
        if result.returncode or "sorryAx" in result.stdout:
            raise RuntimeError(result.stdout)
    elif result.returncode == 0 or not all(x in result.stdout for x in reject):
        raise RuntimeError("Unexpected result on the altered copy\n" + result.stdout)


def compare(folder):
    for name in FILES:
        dest = folder / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        copyfile(ROOT / name, dest)
    grid = folder / "rectangles/east/board.txt"
    python = [sys.executable, "-B", grid.with_name("replay.py")]
    lean = [
        "lake", "env", "lean", "-j1", "-s262144", "-DautoImplicit=false",
        "--trust=0", folder / "lean/EastGrid.lean",
    ]
    check(python)
    check(lean)
    print("Both readers accepted the original grid.")
    header, *rows = grid.read_bytes().splitlines(keepends=True)
    if rows[0][26:28] != b".X" or sum(row.count(b"X") for row in rows) != 116:
        raise ValueError("Unexpected initial grid")
    rows[0] = rows[0][:26] + b"X." + rows[0][28:]
    grid.write_bytes(header + b"".join(rows))
    print("Moved one mark from column 27 to 26 in row 0. The count remains 116.")
    check(python, reject=["ValueError: Grid and JSON disagree"])
    check(lean, reject=[
        "EastGrid.format_ok' does not depend on any axioms",
        "cells = List.map", "EastSeed.candidate.input", "is false",
    ])
    print("Python rejected the coordinates. Lean accepted the format and rejected input_eq.")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        compare(Path(tmp).resolve())
