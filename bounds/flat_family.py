"""Classify all 256 XOR combinations of eight edits to the flat spiral seed."""

import argparse
import contextlib
import csv
import io
import json
from collections import Counter
from functools import lru_cache
from pathlib import Path

from rect_examples import Examples, demand, entrance, expand
from rect_release import Walk, clock, future, load
from startup import BOARD, check, step

FLAT = Path(__file__).resolve().parents[1] / "rectangles/flat/seed.json"
TARGET = (-2, -4)
LIMIT = 800 * 104

# Each entry records a change in delay and a set of sites to toggle.
# Bit 0 is the first entry. Two toggles of the same site cancel.
BASIS = (
    (80, ((9, 6), (9, 7), (10, 1), (10, 7), (12, -1), (14, 1))),
    (-8, ((11, 10), (13, 10))),
    (36, ((-11, 15), (-9, 15))),
    (180, ((-14, 1), (-12, 3), (-10, 2), (-9, 2))),
    (32, ((-17, 12), (-15, 12), (-15, 14), (-11, 11))),
    (12, ((0, 21), (2, 21))),
    (-112, ((9, 6), (9, 7), (10, -3), (10, 1), (10, 7), (12, -4), (12, 1), (13, -2))),
    (-8, ((13, 13), (13, 15))),
)


def apply(base, mask):
    marks = base.copy()
    t = 14221
    for i, (delay, sites) in enumerate(BASIS):
        if mask & (1 << i):
            marks.symmetric_difference_update(sites)
            t += delay
    return marks, t


def highway(black, block, end):
    """Certify all translates of a block from the actual board at its end."""
    check(len(block) == 104, "wrong block length")
    (a, b), h = block[0]
    (c, d), j = end
    dx, dy = c - a, d - b
    if h != j or abs(dx) != 2 or abs(dy) != 2:
        return False
    sx, sy = dx // 2, dy // 2
    old, rear = black.copy(), {}
    for (x, y), _ in block:
        old.symmetric_difference_update({(x, y)})
        u, v = x * sx, y * sy
        line = u - v, u % 2
        rear[line] = min(rear.get(line, u), u)
    defect = black ^ {(x + dx, y + dy) for x, y in old}
    for x, y in defect:
        u, v = x * sx, y * sy
        line = u - v, u % 2
        if line in rear and u > rear[line]:
            return False
    return True


def blank_highway():
    pose, black = ((0, 0), 0), set()
    for _ in range(10088):
        pose, _ = step(black, pose)
    block, turns = [], []
    for _ in range(104):
        block.append(pose)
        pose, turn = step(black, pose)
        turns.append(turn)
    word = "".join(turns)
    check(highway(black, block, pose), "failed blank-ant guard")
    check((word + word).find(word, 1) == 104, "period below 104")
    return word


def verify(calc, seed, output=None):
    base, start, time, x, y = seed
    check(start == ((18, -3), 1) and len(base) == 126, "wrong flat seed")
    walk = Walk(calc, *TARGET)
    check((x, y) == walk.regular, "wrong ordinary checkpoint")
    more = clock(x, y) - clock(*TARGET)
    check(time == 14221 + more, "wrong starting delay")
    end = entrance(*TARGET)
    _, trace, a, b = calc.prefix(*TARGET)
    check((a, b) == walk.regular, "inconsistent regular entrance")
    required = demand(expand(calc.grid, a, b), trace)
    fixed = {p[0] for p, _ in trace}

    @lru_cache(None)
    def active(q):
        return q in fixed or future(q, a, b, calc.footprint)

    standard = blank_highway() * 2
    result, seen, totals = [], set(), Counter()
    for mask in range(256):
        initial, expected = apply(base, mask)
        seen.add(frozenset(initial))
        check(
            len(initial) == 126 + 4 * int(bool(mask & 1) and not (mask & 64)),
            "wrong weighted count",
        )
        pose, ink, word, block = start, initial.copy(), [], []
        actual = first = offset = highway_at = None
        for t in range(1, LIMIT + 1):
            block.append(pose)
            pose, c = step(ink, pose)
            word.append(c)
            if pose == end and not any(map(active, ink ^ required)):
                actual = t
                walk.verify(ink)
                first, offset = walk.first("".join(word))
                break
            if t % 104 == 0:
                if "".join(word[-104:]) in standard and highway(ink, block, pose):
                    highway_at = t - 104
                    break
                block.clear()
        check(actual is not None or highway_at is not None, "unclassified mask")
        legal = (not (mask & 1) or bool(mask & 64)) and (
            not (mask & 8) or bool(mask & 16)
        )
        check((actual is not None) == legal, "unexpected outcome")
        if legal:
            check(actual == expected, "nonadditive delay")
            check(
                (first, offset) == (actual - 1063, 6073), "wrong earliest signed match"
            )
        kind = "spiral" if legal else "highway"
        totals[len(initial), kind] += 1
        result.append((mask, len(initial), kind, actual, first, offset, highway_at))
        if actual is not None and output:
            data = dict(
                pos=start[0],
                heading=start[1],
                steps=actual + more,
                x=x,
                y=y,
                black=sorted(initial),
            )
            path = output / f"flat-{mask:02x}.json"
            path.write_text(json.dumps(data) + "\n", encoding="utf-8")
    check(len(seen) == 256, "dependent edit masks")
    check(
        totals == {(126, "spiral"): 144, (126, "highway"): 48, (130, "highway"): 64},
        "unexpected class sizes",
    )
    print("Counts", sorted(totals.items()))
    times = [row[3] for row in result if row[3] is not None]
    print("Signed checkpoint range", min(times), max(times))
    print("Latest highway witness", max(row[6] for row in result if row[6] is not None))
    return result


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--board", type=Path, default=BOARD)
    ap.add_argument("--seed", type=Path, default=FLAT)
    ap.add_argument("--table", type=Path, help="CSV with every combination")
    ap.add_argument("--save", type=Path, help="directory for accepted seeds")
    args = ap.parse_args()
    if args.save:
        args.save.mkdir(exist_ok=True, parents=True)
    with contextlib.redirect_stdout(io.StringIO()):
        calc = Examples(args.board)
    result = verify(calc, load(args.seed), args.save)
    if args.table:
        with args.table.open("w", newline="", encoding="utf-8") as f:
            writer = csv.writer(f)
            writer.writerow(
                (
                    "mask",
                    "count",
                    "class",
                    "checkpoint",
                    "first",
                    "offset",
                    "highway_at",
                )
            )
            writer.writerows(result)


if __name__ == "__main__":
    main()
