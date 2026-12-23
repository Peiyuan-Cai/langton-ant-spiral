"""Reconstruct the 116-cell board from the 126-cell board and saved edits.

Check every intermediate spiral using the reference grid. The two half-board
files and the edit log are witnesses, so no stochastic search is required.
"""

from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from rectangles.check import certify, load, pose
from verify import Board, reference, require, run


@lru_cache(None)
def signed_tail(x):
    """The four prescribed laps from (x,-4) to (x+4,0)."""
    _, _, base = run(reference(), 2488)
    b, v, a = base[:303], base[303:335], base[-651:-288]
    return b"".join(
        b + v * (7 + i) + b + v * (9 + x + i) + b + v * (5 + i) + a + v * (9 + x + i)
        for i in range(4)
    )


def verify(seed, t, x=-3):
    tail = signed_tail(x)
    entry, _, _ = run(seed, t)
    require((entry.pos, entry.heading) == pose(x, -4), "Wrong signed entrance")
    _, _, actual = run(entry, len(tail))
    require(actual == tail, "Wrong signed lap turns")
    # Some temporary marks may remain unused. They still enter the difference set.
    *_, last = certify(seed, t + len(tail), x + 4, 0, require_reads=False)
    return last


def crossings(seed, t):
    """Events across the line y = 1.5, plus departure counts on each side."""
    end, sites, bits = run(seed, t)
    heading = seed.heading
    events = []
    for (x, y), q, bit in zip(sites, sites[1:] + [end.pos], bits, strict=True):
        turn = (heading + 1 - 2 * bit) % 4
        if (y > 1) != (q[1] > 1):
            events.append((x, y, heading, turn))
        heading = turn
    north = sum(y > 1 for _, y in sites)
    return events, north, t - north


def contract():
    original, total, x, y = load("flat")
    require((len(original.black), total, x, y) == (126, 23405, 2, 0), "Wrong parent")
    t = total - len(signed_tail(-2))
    verify(original, t, -2)
    edits = {(-10, -9), (-9, -15), (-7, -13), (-6, -15), (-6, -13), (-5, -13), (5, -10)}
    donor = Board(original.black ^ edits, original.pos, original.heading)
    require(len(donor.black) == 127, "Wrong donor count")
    verify(donor, 14165, -2)
    events, north, south = crossings(donor, 14165)
    require(events == crossings(original, t)[0] and len(events) == 79, "Changed crossings")

    def half(name, header):
        row, *lines = (HERE / (name + ".half")).read_text().splitlines()
        require(tuple(map(int, row.split())) == header, "Wrong half-board header")
        marks = {tuple(map(int, line.split())) for line in lines}
        require(len(marks) == len(lines) == header[-1], "Repeated or missing site")
        require(all((y > 1) == (name == "north") for _, y in marks), "Wrong side")
        return marks

    top = half("north", (1, -2, 14, 2, 0, -1056, 153))
    bottom = half("south", (-2, -2, 14, 1, 1, -552, 110))
    seed = Board(frozenset(top | bottom), (14, 1), 1)
    shifted = [(a + (2 if a < -2 else -2), b, d, h) for a, b, d, h in events]
    require(crossings(seed, 12557) == (shifted, north - 1056, south - 552), "Bad join")
    print("All 79 shifted crossings agree. The two halves give 263 marks.")
    return seed, 12557


def edge_counts(seed, t):
    end, sites, _ = run(seed, t)
    return Counter(zip(sites, sites[1:] + [end.pos], strict=True))


def check_transfer(parent, child):
    """Compare both the initial colors and the directed edge counts on each component."""
    changes = {
        (-13, 14), (-9, 13), (-7, 15), (-5, 10), (-4, 13), (-3, 13), (-3, 18),
        (-2, 17), (-1, 15), (2, 21), (3, 9), (4, 12), (4, 21), (7, 10), (8, 14), (10, 14),
    }
    a, t = parent
    c, u = child
    b = Board(a.black ^ changes, a.pos, a.heading)
    require((len(a.black), len(b.black), len(c.black)) == (123, 123, 122), "Wrong counts")
    verify(b, 13549)
    left, right, result = edge_counts(a, t), edge_counts(b, 13549), edge_counts(c, u)
    graph = defaultdict(set)
    for p, q in left.keys() | right.keys():
        if left[p, q] != right[p, q]:
            graph[p].add(q)
            graph[q].add(p)
    remaining = set(graph) | changes
    sizes, selected = [], set()
    while remaining:
        component = {remaining.pop()}
        todo = list(component)
        while todo:
            new = graph[todo.pop()] & remaining
            todo.extend(new)
            component.update(new)
            remaining.difference_update(new)
        sizes.append(len(component))
        if len(component) in (109, 12, 11):
            selected.update(component)
    require(sorted(sizes) == [1, 4, 11, 12, 43, 109], "Wrong components")
    require(c.black == a.black ^ (selected & changes), "Wrong color transfer")
    for edge in left.keys() | right.keys() | result.keys():
        source = right if edge[0] in selected else left
        require(result[edge] == source[edge], "Wrong edge count")
    print("The 122-mark board transfers three of six components from the second parent.")


def states():
    seed, t = contract()
    yield seed, t
    rows = (HERE / "edits.txt").read_text().splitlines()
    require(len(rows) == 190, "Unexpected edit count")
    for i, row in enumerate(rows, 1):
        t, x, y, d, count, k, *tail = map(int, row.split())
        changes = set(zip(tail[::2], tail[1::2], strict=True))
        require(0 < k == len(changes) and d in range(4), f"Bad edit {i}")
        seed = Board(seed.black ^ changes, (x, y), d)
        require(len(seed.black) == count, f"Wrong population at edit {i}")
        yield seed, t


def main():
    path = list(states())
    unread = []
    for i, (seed, t) in enumerate(path):
        last = verify(seed, t)
        if last is None:
            unread.append(i)
        if i in (0, 109, 129, 147, 148, 156, 157, 158, 174, 178, 190):
            print(f"Edit {i:3d}  {len(seed.black)} marks  signed {t}  comparison {t + 8928}")
    check_transfer(path[147], path[148])
    upper = {p for p in path[148][0].black if p[1] >= 0}
    lower = {p for p in path[156][0].black if p[1] < 0}
    require(upper | lower == path[157][0].black, "Wrong 120-mark combination")
    previous, old_t = path[188]
    launch, new_t = path[189]
    after, _, bits = run(launch, 5)
    require(after == previous and new_t == old_t + 5, "Wrong five-step prefix")
    require(bits == bytes([0, 0, 0, 0, 1]), "Wrong turns in the new prefix")
    final, t = path[-1]
    require(final.black == launch.black - {(11, -7)} and t == new_t + 4, "Wrong last edit")
    require((final.pos, final.heading) == (launch.pos, launch.heading), "Wrong launch")
    _, sites, _ = run(launch, new_t)
    require(sites.index((11, -7)) == 9247, "Wrong first read of the last deletion")
    print("The five turns RRRRL recover edit 188 exactly. The last deletion adds four turns.")
    require((final, t + len(signed_tail(-3)), 1, 0) == load("east"), "Wrong final input")
    require(last == 9300, "Wrong final read time")
    print("Edits with unused marks at the ordinary comparison", unread)
    print("PASS. All 190 edits passed the infinite guard. The final board matches east.")


if __name__ == "__main__":
    main()
