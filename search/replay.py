#!/usr/bin/env python3
"""Reproduce the reduction from Muller's pinned board, one edit at a time.

All edges are checked independently of how the search found them. No RNG,
optimizer, C++ compiler, or third-party Python package is needed.
"""
import argparse
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify import ROOT, Board, cells, check, load_seed, muller, natural, read_json, require, run

HISTORY = ROOT / "search/history.jsonl"


def states():
    board = muller()
    yield board, 26458, None
    for i, line in enumerate(HISTORY.read_text().splitlines(), 1):
        row = read_json(line)
        box = row["rect"]
        require(isinstance(box, list) and len(box) == 4 and all(type(x) is int for x in box)
                and box[0] <= box[2] and box[1] <= box[3], f"Bad bounds in edit {i}")
        natural(row["steps"])
        natural(row["count"])
        remove, add = cells(row["remove"]), cells(row["add"])
        require(remove <= board.black, f"Edit {i} deletes a white cell")
        require(not add & board.black, f"Edit {i} adds an existing mark")
        board = Board((board.black-remove) | add, board.pos, board.heading)
        require(len(board.black) == row["count"], f"Edit {i} count mismatch")
        yield board, row["steps"], row


def path(board, steps):
    _, sites, bits = run(board, steps)
    h = board.heading
    events = []
    for (x, y), c in zip(sites, bits):
        h = (h+1-2*c) % 4
        events.append((x, y, h, c))
    return events


def outside(events, bounds):
    x0, y0, x1, y1 = bounds
    return [e for e in events if not (x0 <= e[0] <= x1 and y0 <= e[1] <= y1)]


def compare(old, new, earlier, later, row):
    """Check the exterior read transcript and the mod-4 row/column invariant."""
    x0, y0, x1, y1 = row["rect"]
    require(all(x0 <= x <= x1 and y0 <= y <= y1 for x, y in old.black ^ new.black),
            "Edit is not contained in its rectangle")
    require(outside(earlier, row["rect"]) == outside(later, row["rect"]),
            "Exterior read sequence changed")
    row_sums, col_sums = Counter(), Counter()
    changes = Counter()
    for events, sign in ((earlier,-1), (later,1)):
        for x, y, _, c in events:
            changes[x,y] += sign * (1-2*c)
    for (x, y), amount in changes.items():
        row_sums[y] += amount if x % 2 == 0 else -amount
        col_sums[x] += amount if y % 2 == 0 else -amount
    require(all(n % 4 == 0 for n in (*row_sums.values(), *col_sums.values())),
            "Broken alternating-sum invariant")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--windows", action="store_true", help="check exterior words and residues too")
    ap.add_argument("--verbose", action="store_true", help="print each step")
    args = ap.parse_args()
    tally = Counter()
    old_events = old = None
    for i, (new, steps, row) in enumerate(states()):
        result, _ = check(new, steps, 3)
        if args.verbose or not i:
            print(f"{i:3d}   marks {result['count']:3d}   delay {steps:5d}   hits {result['hits']}")
        if i:
            tally[len(new.black)-len(old.black)] += 1
        if args.windows:
            events = path(new, steps)
            if i:
                compare(old, new, old_events, events, row)
            old_events = events
        old = new
    require(i == 290, "Wrong number of edits")
    require((new, steps, 3) == load_seed(ROOT / "seed.json"), "History does not end at seed.json")
    print(f"PASS: {i} edits, {i+1} verified boards, final population {len(new.black)}")
    print("Changes in population and frequencies", dict(sorted(tally.items())))
    if args.windows:
        print("All exterior read sequences and mod-4 row and column sums agree.")


if __name__ == "__main__":
    main()
