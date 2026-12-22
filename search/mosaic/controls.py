"""Produce a three-way donor control with two extra marks per board."""

import argparse
from pathlib import Path


def index(p):
    return p[0] + 64 + (p[1] + 64) * 128


def make(seed, out):
    source = seed.read_text().splitlines()
    t, x, y, h, n = map(int, source[0].split())
    b = {tuple(map(int, line.split())) for line in source[1:]}
    assert (t, x, y, h, n) == (22534, 21, 1, 0, 146) and len(b) == 146
    marks = [(-31, -24), (0, -18), (38, 31)]
    delays = [-4, -4, -8]
    assert not b.intersection(marks)
    with open(out / "control.arc", "w") as archive:
        for i in range(3):
            d = set(marks) - {marks[i]}
            delay = t + sum(delays) - delays[i]
            with open(out / f"control{i}.in", "w") as f:
                print(delay, x, y, h, n + 2, file=f)
                for p in sorted(b | d, key=index):
                    print(*p, file=f)
            if i:
                print(
                    i,
                    n + 2,
                    delay,
                    0,
                    0,
                    0,
                    2,
                    index(marks[0]),
                    index(marks[i]),
                    file=archive,
                )


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("seed", type=Path)
    ap.add_argument("out", type=Path)
    args = ap.parse_args()
    make(args.seed, args.out)
