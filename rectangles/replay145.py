"""Replay the nine changes from w146 on the (1, 0) rectangular target.

Usage: python3 replay145.py 741.in w146.in [output.in]
Only the Python standard library is required. All states use paper coordinates.
"""

import sys
from pathlib import Path

STEP = ((0, 1), (1, 0), (0, -1), (-1, 0))
# Every pair lists the deleted and newly black sites in one transition.
EAST = [
    ([(4, 23)], [(3, 27), (4, 26)]),
    ([(3, 27), (3, 29)], [(3, 28)]),
    ([], [(5, 23)]),
    ([(5, 23), (10, 19)], [(8, 19)]),
]
WEST = [
    ([], [(-8, 24)]),
    ([(-13, 24), (-11, 24), (-8, 24)], [(-14, 22), (-13, 21)]),
    ([], [(-9, 18)]),
    ([(-14, 17), (-9, 18)], [(-13, 19)]),
    ([(-16, 13), (-15, 12)], [(-13, 15)]),
]


def read(path, expected):
    lines = Path(path).read_text().splitlines()
    _, x, y, heading, count = map(int, lines[0].split())
    marks = {tuple(map(int, line.split())) for line in lines[1:]}
    if (
        (x, y, heading, count) != expected
        or count != len(marks)
        or count != len(lines) - 1
    ):
        raise ValueError("Invalid starting configuration")
    return marks


def trace(marks, x, y, limit):
    grid = set(marks)
    heading = 0
    for t in range(limit + 1):
        yield t, (x, y), heading, grid
        heading = (heading + (3 if (x, y) in grid else 1)) % 4
        grid.symmetric_difference_update({(x, y)})
        dx, dy = STEP[heading]
        x, y = x + dx, y + dy


def fold(u):
    return u + 2 if u < 0 else u - 2


def main():
    base = read(sys.argv[1], (-8, 40, 0, 741))
    marks = read(sys.argv[2], (21, 1, 0, 146))
    footprint = {z for _, z, _, _ in trace(base, -8, 40, 2487)}
    # Lift the reference pattern by one horizontal expansion.
    target = {(u, y) for x, y in base for u in (x - 2, x + 2) if fold(u) == x}

    def join(seed):
        for t, p, heading, grid in trace(seed, 21, 1, 26000):
            if p != (-10, 40) or heading:
                continue
            todo = [(fold(x), y) for x, y in target ^ grid]
            closed = set()
            while todo:
                z = todo.pop()
                if z not in closed:
                    closed.add(z)
                    todo.append((fold(z[0]), fold(z[1])))
            if closed.isdisjoint(footprint):
                return t, len(closed)
        raise ValueError("No valid join within the replay limit")

    for i, (removed, added) in enumerate([([], [])] + EAST + WEST):
        if not marks.issuperset(removed) or not marks.isdisjoint(added):
            raise ValueError(f"Change {i} conflicts with the current board")
        marks.difference_update(removed)
        marks.update(added)
        t, size = join(marks)
        print(f"{i}  marks {len(marks)}  steps {t}  closure {size}")
    if len(sys.argv) > 3:
        with Path(sys.argv[3]).open("w") as f:
            print(t, 21, 1, 0, len(marks), file=f)
            for x, y in sorted(marks, key=lambda z: z[::-1]):
                print(x, y, file=f)


if __name__ == "__main__":
    main()
