"""Reconstruct the 143-to-142 chain from two .in files using only Python 3.

Usage: python3 replay142.py 741.in 143.in [output.in]
Assumes the standard reference spiral theorem and its 2,488-step read set.
"""

from pathlib import Path
import sys


# Each tuple gives the deleted sites, added sites and observed joining time.
CHANGES = [
    ([], [], 21430),
    ([(-5, -11)], [(-5, -9)], 21262),
    ([], [(-14, -5)], 21262),
    ([(-17, 1), (-14, -5), (-14, -4)], [(-18, -1), (-17, -5), (-16, -5)], 20818),
    ([(-19, -6), (-18, -5), (-17, -5), (-16, -5)], [(-19, -7), (-16, -6)], 20978),
]


def read(path, expected):
    lines = Path(path).read_text().splitlines()
    header = tuple(map(int, lines[0].split()))
    sites = {tuple(map(int, line.split())) for line in lines[1:]}
    if header != expected or len(sites) != expected[-1] or len(sites) != len(lines) - 1:
        raise ValueError("Invalid input board")
    return sites


def run(seed, x, y, steps):
    grid = set(seed)
    direction = 0
    seen = set()
    for _ in range(steps):
        seen.add((x, y))
        direction = (direction + (-1 if (x, y) in grid else 1)) % 4
        grid.symmetric_difference_update({(x, y)})
        dx, dy = ((0, 1), (1, 0), (0, -1), (-1, 0))[direction]
        x, y = x + dx, y + dy
    return (x, y, direction), grid, seen


def closure(changes):
    def fold(n):
        return n + 2 if n < 0 else n - 2

    closed = set()
    for z in changes:
        while z not in closed:
            closed.add(z)
            z = (fold(z[0]), fold(z[1]))
    return closed


def main():
    target = read(sys.argv[1], (0, -8, 40, 0, 741))
    marks = read(sys.argv[2], (21430, 19, 1, 0, 143))
    _, _, footprint = run(target, -8, 40, 2488)
    for index, (removed, added, steps) in enumerate(CHANGES):
        if not marks.issuperset(removed) or not marks.isdisjoint(added):
            raise ValueError(f"Change {index} conflicts with the current board")
        marks.difference_update(removed)
        marks.update(added)
        pose, grid, seen = run(marks, 19, 1, steps)
        closed = closure(grid ^ target)
        if pose != (-8, 40, 0) or not closed.isdisjoint(footprint):
            raise ValueError(f"Change {index} failed the spiral agreement test")
        print(
            f"{index}  marks {len(marks)}  steps {steps}  "
            f"closure {len(closed)}  unread {len(marks - seen)}"
        )
    if len(sys.argv) > 3:
        with Path(sys.argv[3]).open("w") as f:
            print(steps, 19, 1, 0, len(marks), file=f)
            for x, y in sorted(marks, key=lambda z: z[::-1]):
                print(x, y, file=f)


if __name__ == "__main__":
    main()
