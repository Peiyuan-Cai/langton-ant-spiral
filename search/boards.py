#!/usr/bin/env python3
"""Make inputs for the optional optimizer or convert one of its outputs to JSON."""
import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from search.replay import states
from verify import ROOT, Board, check, load_seed, reference, require


def write(path, b, t):
    with path.open("w") as output:
        print(t, *b.pos, b.heading, len(b.black), file=output)
        for p in sorted(b.black, key=lambda q: q[::-1]):
            print(*p, file=output)


def prepare(directory):
    directory.mkdir(parents=True, exist_ok=True)
    write(directory / "741.in", reference(), 0)
    current, delay, k = load_seed(ROOT / "seed.json")
    check(current, delay, k)
    write(directory / "173.in", current, delay)
    # The integrated 197-cell seed was reached on edit 197.
    board, steps, _ = next(v for i, v in enumerate(states()) if i == 197)
    require((len(board.black), steps) == (197, 27310), "Unexpected intermediate board")
    check(board, steps, 3)
    write(directory / "197.in", board, steps)


def convert(path, k):
    header, *rows = path.read_text().splitlines()
    t, x, y, h, n = map(int, header.split())
    require(len(rows) == n, "Bad cell count")
    data = dict(black=sorted(list(map(int, s.split())) for s in rows),
                pos=[x,y], heading=h, steps=t, k=k)
    check(Board.parse(data), t, k)
    print(json.dumps(data))


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    group = ap.add_mutually_exclusive_group(required=True)
    group.add_argument("--prepare", type=Path, metavar="DIR")
    group.add_argument("--convert", type=Path, metavar="FILE")
    ap.add_argument("--lap", type=int, default=3)
    args = ap.parse_args()
    if args.prepare:
        prepare(args.prepare)
    else:
        convert(args.convert, args.lap)
