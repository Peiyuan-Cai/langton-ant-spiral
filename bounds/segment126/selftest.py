#!/usr/bin/env python3
"""Check three independently constructed repairs, each costing one extra seed cell."""

import argparse
import json
import subprocess
import tempfile
from pathlib import Path


def trace(dark, steps):
    x, y, h = 18, -3, 1
    b = set(dark)
    word = bytearray()
    for _ in range(steps):
        c = (x, y) in b
        word.append(c)
        b.symmetric_difference_update({(x, y)})
        h = (h + 1 + 2 * c) % 4
        dx, dy = ((0, 1), (1, 0), (0, -1), (-1, 0))[h]
        x, y = x + dx, y + dy
    require((x, y, h) == (-12, 40, 0), "unexpected final pose")
    return word


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("solver", type=Path)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--sparse", action="store_true", help="test sparse_bound")
    args = parser.parse_args()
    rows = Path(__file__).with_name("ce126.in").read_text().splitlines()
    require(rows[0].strip() == "23405 18 -3 1 126", "wrong control seed")
    baseline = {tuple(map(int, line.split())) for line in rows[1:]}
    require(len(baseline) == 126, "bad control count")
    word = trace(baseline, 23405)

    # Each tuple is an extra initial black cell, the first disagreement,
    # the altered block length and the length needed to restore ce126.
    cases = [
        ((-14, 16), 5393, 4, 0),  # deletion
        ((10, 0), 113, 0, 4),     # insertion
        ((-1, 6), 3702, 29, 17),  # unequal nonzero lengths
    ]
    for cell, a, old, new in cases:
        altered = baseline | {cell}
        steps = 23405 + old - new
        trial = trace(altered, steps)
        require(len(altered) == 127, "extra cell already marked")
        require(word[:a] == trial[:a] and word[a] != trial[a], "wrong first mismatch")
        require(word[a + new:] == trial[a + old:], "wrong common suffix")

        with tempfile.TemporaryDirectory() as directory:
            seed = Path(directory) / "trial.in"
            out = Path(directory) / "hit"
            with seed.open("w") as f:
                print(steps, 18, -3, 1, len(altered), file=f)
                for p in sorted(altered):
                    print(*p, file=f)
            # A single first-cut index is sufficient for this positive test.
            cmd = [str(args.solver.resolve()), str(args.reference), str(seed), "2", "0",
                   str(new)]
            if args.sparse:
                cmd += ["1", "0"]
            cmd += [str(out), str(a), str(a+1)]
            run = subprocess.run(cmd, capture_output=True, text=True)
            require(run.returncode == 0, run.stdout + run.stderr)
            file = Path(directory) / f"hit126_{a}_{a+old}.json"
            require(file.exists(), run.stdout + run.stderr)
            hit = json.loads(file.read_text())
            require(set(map(tuple, hit["black"])) == baseline, "wrong recovered seed")
            require(hit["steps"] == 23405 and (hit["x"], hit["y"]) == (2, 0), "wrong recovered timing")
            require(hit["pos"] == [18, -3] and hit["heading"] == 1, "wrong pose")
        print(f"Recovered ce126 by replacing {old} steps with {new} at t={a}")


if __name__ == "__main__":
    main()
