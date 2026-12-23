"""Check the second contraction, three compatible edits and the final search."""

from pathlib import Path
import argparse
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from records.check import advance
from rectangles import narrow
from rectangles.check import DIR, certify, load
from search.boards import write
from search.replay import compare, path
from verify import Board, cells, natural, point, read_json, reference, require, run

DATA = DIR / "slim"
START = (-4, 40)


def extra_laps():
    _, _, base = run(reference(), 2488)
    b, v, a = base[:303], base[303:335], base[-651:-288]
    first = b + v * 11 + b + v * 7 + b + v * 9 + a + v * 7
    second = b + v * 12 + b + v * 8 + b + v * 10 + a + v * 8
    require((len(first), len(second)) == (2360, 2488), "Incorrect lap lengths")
    return first + second


def signed_join(board, t, turns, final=False):
    """Compare at the ordinary rectangular target, without trusting a supplied mask."""
    begin, visits, _ = run(board, t)
    require((begin.pos, begin.heading) == (START, 0), "Missed the inner entrance")
    end, _, actual = run(begin, len(turns))
    require(actual == turns, "Wrong inner laps")
    expected = certify(board, t + len(turns), 0, 2, require_reads=final)
    require(expected[0] == end, "Exit mismatch")
    if final:
        require(not (board.black - set(visits)), "Unread mark at inner entrance")
    return expected[-1]


def combine(parent, t, export):
    changes = read_json((DATA / "changes.json").read_text())
    require(len(changes) == 3 and len(parent.black) == 140, "Expected three edits")
    parts, union = [], set()
    for item in changes:
        removed, added = cells(item["remove"]), cells(item["add"])
        require(removed <= parent.black and not added & parent.black, "Invalid edit")
        require(len(removed) == len(added) + 1, "Each region should save one mark")
        toggle = removed | added
        require(not toggle & union, "Edit supports overlap")
        union |= toggle
        pos = point(item.get("pos", parent.pos))
        facing = natural(item.get("heading", parent.heading))
        require(facing < 4 and type(item["offset"]) is int, "Bad heading or offset")
        parts.append((toggle, pos, facing, item["offset"]))
    require([a[3] for a in parts] == [20, -20, -330], "Unexpected changes in duration")
    require(
        all(row[1:3] == (parent.pos, parent.heading) for row in parts[:2]), "Moved head"
    )
    extra = extra_laps()
    for mask in range(8):
        marks, tx = parent.black, t
        pos, heading = parent.pos, parent.heading
        for i, (toggle, start, direction, delta) in enumerate(parts):
            if mask & (1 << i):
                marks = marks ^ toggle
                tx += delta
                pos, heading = start, direction
        current = Board(frozenset(marks), pos, heading)
        require(len(current.black) + mask.bit_count() == 140, "Nonadditive count")
        last = signed_join(current, tx, extra, True)
        if export:
            write(export / f"choice-{mask}.in", current, tx)
        print(
            f"Choice {mask:03b}  marks {len(marks)}  inner delay {tx}  read by {last}"
        )
    return current, tx


def apply_history(name, board, delay, export, windows):
    steps = (DATA / f"{name}.jsonl").read_text().splitlines()
    extra = extra_laps()
    unread = []
    for i, line in enumerate(steps, 1):
        row = read_json(line)
        if name == "history" and i == 2:
            new, t = narrow.fold(board, delay, row["fold"])
            require(
                (len(new.black), t) == (row["count"], row["steps"]), "Bad contraction"
            )
        else:
            new, t = advance(board, row)
            if windows:
                compare(board, new, path(board, delay), path(new, t), row)
        if name == "history" and i == 1:
            first, _, _ = run(new, t)
            require((first.pos, first.heading) == (narrow.ENTRANCE, 0), "Bad parent")
            require(run(first, 2424)[2] == narrow.shortened(), "Wrong parent lap")
            certify(new, t + 2424, 0, 1)
        elif signed_join(new, t, extra) is None:
            unread.append(i)
        if export:
            write(export / f"{name}-{i}.in", new, t)
        board, delay = new, t
    print(
        f"{name.capitalize()} checked {len(steps)} edits. Unread marks on edits {unread}."
    )
    return board, delay


def replay(windows=False, export=None):
    origin, t = narrow.replay(windows, until=69)
    require((len(origin.black), t) == (140, 18402), "Wrong source")
    base, t = apply_history("history", origin, t, export, windows)
    parent, t = combine(base, t, export)
    board, t = apply_history("final", parent, t, export, windows)
    signed_join(board, t, extra_laps(), True)
    require((board, t + 4848, 0, 2) == load("slim"), "Final input differs")
    if export:
        write(export / "result.in", board, t)
    print(f"Final population {len(board.black)}. Ordinary comparison at {t + 4848}.")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--windows", action="store_true")
    ap.add_argument(
        "--export", type=Path, help="save all boards and the optimizer mask"
    )
    args = ap.parse_args()
    if args.export:
        args.export.mkdir(parents=True, exist_ok=True)
        narrow.search_mask(
            args.export / "m2_0.goal",
            origin=START,
            word=extra_laps(),
            height=2,
            size=(13011, 709),
        )
    replay(args.windows, args.export)
