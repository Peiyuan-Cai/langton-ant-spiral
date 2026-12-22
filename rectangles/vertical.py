"""Independently reconstruct the 127- and 126-mark rectangular seeds.

Every intermediate check uses the reference grid, the full projected
difference set and its closure. No generated search mask is required.
"""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from rectangles.check import certify, load
from verify import ROOT, Board, load_seed, require, run

DIR = ROOT / "search/chronology"


def passage(seed, t):
    end, sites, bits = run(seed, t)
    d = seed.heading
    poses = []
    for p, bit in zip(sites, bits, strict=True):
        poses.append((*p, d))
        d = (d + 1 - 2 * bit) % 4
    poses.append((*end.pos, end.heading))
    return [(a, b) for a, b in zip(poses, poses[1:]) if (a[0] < -1) != (b[0] < -1)]


def pair(name, t, pose):
    cells = set()
    for side, limit in (("east", -2), ("west", 1)):
        lines = (DIR / "examples" / f"{name}_{side}.half").read_text().splitlines()
        lo, center, x, y, d, delay, n = map(int, lines[0].split())
        marks = {tuple(map(int, row.split())) for row in lines[1:]}
        require((lo, center) == (limit, 8), "Wrong dividing line or threshold")
        require(n == len(lines) - 1 == len(marks), "Duplicate or missing marks")
        east = side == "east"
        require(all((a >= -1) == east for a, b in marks), "Mark on wrong side")
        if east:
            require((x, y, d) == pose, "Wrong entrance to the first half")
        t += delay
        cells.update(marks)
    return Board(frozenset(cells), pose[:2], pose[2]), t


def guard(seed, t, depth):
    x = depth - 2
    end, _, _ = run(seed, t)
    require((end.pos, end.heading) == ((-4, 40 - 2 * depth), 0), "Wrong early pose")
    offset = sum(2488 + 64 * (-2 - depth + 2 * i) for i in range(depth))
    _, _, _, _, _, last = certify(seed, t + offset, x, 0, require_reads=False)
    return t + offset, last


def reduce(name, case, start, depth, rows):
    seed, t = start
    unread = []

    def checkpoint(i):
        delay, last = guard(seed, t, depth)
        if last is None:
            unread.append(i)
        return delay, last

    checkpoint(0)
    changes = (DIR / f"{name}_reductions.txt").read_text().splitlines()
    require(len(changes) == rows, "Unexpected edit count")
    for i, row in enumerate(changes, 1):
        t, x, y, d, count, k, *tail = map(int, row.split())
        delta = set(zip(tail[::2], tail[1::2], strict=True))
        require(0 < k == len(delta) and len(tail) == 2 * k, "Malformed change")
        require((x, y, d) == (*seed.pos, seed.heading), "Pose changed")
        seed = Board(seed.black ^ delta, (x, y), d)
        require(len(seed.black) == count, "Wrong mark count")
        delay, last = checkpoint(i)
    require(last is not None, "Unused mark in final seed")
    require(
        load(case) == (seed, delay, depth - 2, 0), "Output differs from public board"
    )
    print(
        f"{case}  {rows} local edits  {len(seed.black)} marks  early {t}  comparison {delay}"
    )
    print("Intermediate edits with unread initial marks", unread)
    return seed, t


def main():
    base, t, k = load_seed(ROOT / "records/133/seed.json")
    require(k == 0 and t == 20637 and len(base.black) == 133, "Wrong square parent")
    seed, t = reduce("third", "deep", pair("third", t - 4592, (18, -1, 1)), 3, 45)
    change = {(-9, 17), (-9, 19), (-9, 20), (-6, 20)}
    donor = Board(seed.black ^ change, seed.pos, seed.heading)
    require(len(donor.black) == 129, "Wrong donor weight")
    guard(donor, t, 3)
    events = passage(donor, t)
    require(events == passage(seed, t) and len(events) == 103, "Changed crossing list")
    print("All 103 crossing events agree after changing four sites.")
    final, t = reduce("fourth", "flat", pair("fourth", t, (18, -3, 1)), 4, 49)
    require((len(final.black), t) == (126, 14221), "Wrong final seed")


if __name__ == "__main__":
    main()
