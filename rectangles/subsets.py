"""Check every subset of the eight changes from 137 marks to 135.

The starting pose and all other initial colors are fixed. We search at
every time up to 23,608 for the prescribed two inner laps and the full
infinite rectangular continuation. This is a small local optimum only.
"""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from rectangles.check import back, certify, expand, load
from rectangles.slim import START, DATA, extra_laps
from verify import STEP, Board, cells, close, read_json, reference, require, run, target

LIMIT = 23608


def inputs():
    """Invert the complete history from the published coordinates."""
    board, t, _, _ = load("slim")
    changes = [
        read_json(row) for row in (DATA / "final.jsonl").read_text().splitlines()
    ]
    current = board.black
    for i in reversed(range(len(changes))):
        row = changes[i]
        remove, add = cells(row["remove"]), cells(row["add"])
        require(
            len(current) == row["count"] and not (remove & current) and add <= current,
            "Invalid history",
        )
        require("pos" not in row and "heading" not in row, "Unexpected pose change")
        if i == 2:
            child = current
        current = (current - add) | remove
    require(
        (board.pos, board.heading) == ((18, 2), 0)
        and (len(current), len(child)) == (137, 135),
        "Unexpected inputs",
    )
    return Board(current, board.pos, board.heading), child


def hits(candidate, turns, expected, footprint):
    p, d = candidate.pos, candidate.heading
    marks = set(candidate.black)
    for t in range(LIMIT + 1):
        if (p, d) == (START, 0):
            end, _, word = run(Board(frozenset(marks), p, d), len(turns))
            if word == turns:
                require((end.pos, end.heading) == ((-8, 44), 0), "Unexpected pose")
                guard = close(back(z, 0, 2) for z in end.black ^ expected)
                if not guard & footprint:
                    yield t
        if t == LIMIT:
            break
        d = (d + (3 if p in marks else 1)) % 4
        marks.symmetric_difference_update({p})
        a, b = STEP[d]
        p = p[0] + a, p[1] + b


def main():
    parent, child = inputs()
    region = sorted(parent.black ^ child, key=lambda p: p[::-1])
    require(len(region) == 8, "Wrong toggle count")
    turns = extra_laps()
    expected = expand(reference().black, 0, 2)
    _, _, footprint = target(0)
    good = []
    print("Masks use increasing bit indices in this order", region)
    for mask in range(1 << len(region)):
        changes = {p for i, p in enumerate(region) if mask & (1 << i)}
        marks = parent.black ^ changes
        selected = Board(frozenset(marks), parent.pos, parent.heading)
        for t in hits(selected, turns, expected, footprint):
            certify(selected, t + len(turns), 0, 2, require_reads=False)
            good.append((mask, len(marks), t))
            print(
                f"{mask:08b}   {len(marks)} marks   {t} preliminary steps", flush=True
            )
    require(
        good == [(0, 137, 18008), (1, 138, 18004), (3, 137, 18004), (255, 135, 18080)],
        "Unexpected solutions",
    )
    print("Four successful choices among 256. Unique minimum 135.")


if __name__ == "__main__":
    main()
