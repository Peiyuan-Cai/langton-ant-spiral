"""A contraction through an unmarked channel, followed by a short extra lap."""

import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from records.check import advance
from records.contract import rotate
from rectangles.check import DIR, back, certify, expand, load
from search.boards import write
from search.replay import compare, path
from verify import (
    Board,
    ROOT,
    STEP,
    cells,
    check,
    close,
    load_seed,
    natural,
    read_json,
    reference,
    require,
    run,
    target,
)

ENTRANCE = (-6, 40)


def shortened():
    _, _, base = run(reference(), 2488)
    b, v, a = base[:303], base[303:335], base[-651:-288]
    return b + v * 11 + b + v * 8 + b + v * 9 + a + v * 8


def fold(board, t, details):
    """Shorten the horizontal sides by one connector each."""
    north, south = details["north"], details["south"]
    middle = dict(details["middle"])
    require(
        set(middle) == set(range(-south["cut"], north["cut"] + 1)),
        "Gap in middle rows",
    )
    cuts = []
    for patch in (north, south):
        lo, hi = patch["columns"]
        bounds = [(0, lo, hi)] + patch["bends"]
        for i, (y, u, v) in enumerate(bounds):
            require(u <= v and (not i or y > bounds[i - 1][0]), "Bad bend")
        cuts.append(bounds)

    def slide(p):
        x, y = p
        if y in middle:
            return (x + 2 if x <= middle[y] else x - 2, y)
        side = 0 if y > 0 else 2
        u, v = rotate(p, side)
        _, l, r = next(row for row in reversed(cuts[side // 2]) if row[0] <= v)
        if l - 2 <= u <= r + 2:
            return None
        return rotate((u + 2 if u < l - 2 else u - 2, v), -side)

    marks = set()
    for original in board.black:
        q = slide(original)
        if q is not None:
            require(q not in marks, "Two marks map to one cell")
            marks.add(q)
    pos = slide(board.pos)
    require(pos is not None, "Initial head removed")
    for side, patch in ((0, north), (2, south)):
        for key, bit in (("remove", False), ("add", True)):
            for p in cells(patch[key]):
                q = rotate(p, -side)
                require((q in marks) != bit, "Unexpected correction")
                if bit:
                    marks.add(q)
                else:
                    marks.remove(q)
        t += patch["time_change"]
    return Board(frozenset(marks), pos, board.heading), natural(t)


def search_mask(file, *, origin, word, height, size):
    """Derive the finite part of the required colors for the optional solver."""
    expect = expand(reference().black, 0, height)
    _, _, foot = target(0)
    initial, final = {}, {}
    p, d = origin, 0
    for black in word:
        require(final.get(p, black) == black, "Invalid prescribed word")
        initial.setdefault(p, black)
        final[p] = 1 - black
        d = (d + 1 - 2 * black) % 4
        dx, dy = STEP[d]
        p = p[0] + dx, p[1] + dy
    require((p, d) == ((-8, 40 + 2 * height), 0), "Incorrect handoff")
    for x in range(-64, 64):
        for y in range(-64, 64):
            p = x, y
            if close([back(p, 0, height)]).isdisjoint(foot):
                continue
            bit = int(p in expect)
            require(final.get(p, bit) == bit, "Inconsistent handoff")
            initial.setdefault(p, bit)
    require(
        (len(initial), sum(initial.values())) == size,
        "Unexpected mask",
    )
    with file.open("w") as output:
        print(*origin, 0, len(initial), file=output)
        for p, bit in sorted(initial.items()):
            print(*p, bit, file=output)


def replay(windows=False, export=None, *, until=None):
    b, t, k = load_seed(ROOT / "records/143/seed.json")
    require(k == 0, "Expected the square at lap zero")
    extra = shortened()
    rows = (DIR / "narrow/history.jsonl").read_text().splitlines()
    missing = []
    for i, line in enumerate(rows, 1):
        row = read_json(line)
        if i == 2:
            after, delay = fold(b, t, row["fold"])
            require(
                (len(after.black), delay) == (row["count"], row["steps"]),
                "Unexpected fold",
            )
        else:
            after, delay = advance(b, row)
            if windows and "rect" in row:
                compare(b, after, path(b, t), path(after, delay), row)
        if i == 1:
            check(after, delay, k)
        else:
            first, _, _ = run(after, delay)
            require(
                (first.pos, first.heading) == (ENTRANCE, 0), "Wrong short-lap entrance"
            )
            end, _, turns = run(first, len(extra))
            require(turns == extra, "Wrong short lap")
            verified = certify(after, delay + len(extra), 0, 1, require_reads=False)
            require(verified[0] == end, "Inconsistent comparison")
            if verified[-1] is None:
                missing.append(i)
        if export:
            write(export / f"edit-{i}.in", after, delay)
            if i > 1:
                write(export / f"late-{i}.in", after, delay + len(extra))
        b, t = after, delay
        if i == until:
            return b, t
    require(
        len(rows) > 1 and (b, t + len(extra), 0, 1) == load("narrow"),
        "Wrong final seed",
    )
    require(len(rows) not in missing, "Unused mark in final seed")
    if export:
        write(export / "result.in", b, t)
    print(
        f"Checked {len(rows)} edits from 143. Extra lap {len(extra)}, join {t + len(extra)}."
    )
    print(f"Final size {len(b.black)}. Unused initial marks on edits {missing}.")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--windows", action="store_true")
    ap.add_argument(
        "--export", type=Path, help="save all boards and the optimizer mask"
    )
    args = ap.parse_args()
    if args.export:
        args.export.mkdir(parents=True, exist_ok=True)
        search_mask(
            args.export / "m1_0.goal",
            origin=ENTRANCE,
            word=shortened(),
            height=1,
            size=(12746, 725),
        )
        search_mask(
            args.export / "0_1.goal",
            origin=(-8, 42),
            word=b"",
            height=1,
            size=(12258, 757),
        )
    replay(args.windows, args.export)
