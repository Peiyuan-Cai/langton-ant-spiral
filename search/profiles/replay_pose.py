"""Recover the changed starting pose from a launch search bank.

Usage: python3 replay_pose.py signed138_plus1.in signed138_plus1.goal trial.poses moveB_late.in
Requires only the Python standard library.
"""

from pathlib import Path
import sys


def read(path):
    return [tuple(map(int, row.split())) for row in Path(path).read_text().splitlines()]


def verify(goal, marks, x, y, heading, steps):
    (u, v, d, count), *cells = goal
    if (
        count != len(cells)
        or len({(a, b) for a, b, c in cells if c in (0, 1)}) != count
    ):
        raise ValueError("Malformed target")
    grid = marks.copy()
    for _ in range(steps):
        heading = (heading + (-1 if (x, y) in grid else 1)) % 4
        grid.symmetric_difference_update({(x, y)})
        dx, dy = ((0, 1), (1, 0), (0, -1), (-1, 0))[heading]
        x, y = x + dx, y + dy
    if (x, y, heading) != (u, v, d):
        raise ValueError("Pose mismatch")
    if any(((a, b) in grid) != c for a, b, c in cells):
        raise ValueError("Protected cell mismatch")
    if any(min(p) < -64 or max(p) >= 64 for p in grid):
        raise ValueError("Mark outside target domain")
    print(f"marks {len(marks)}  steps {steps}  final {len(grid)}")


def main():
    (time, x, y, d, n), *points = read(sys.argv[1])
    if (time, x, y, d, n) != (21610, 17, 1, 0, 138) or len(set(points)) != n:
        raise ValueError("Wrong parent")
    goal = read(sys.argv[2])
    board = set(points)
    verify(goal, board, x, y, d, time)
    records = {row[0]: row[1:] for row in read(sys.argv[3])}
    for index in (5, 370, 754, 775):
        parent, iteration, cut, time, n, x, y, d, *changes = records[index]
        marks = board ^ {(p % 128 - 64, p // 128 - 64) for p in changes}
        if len(marks) != n:
            raise ValueError("Wrong bank count")
        verify(goal, marks, x, y, d, time)
    if (x, y, d) != (20, 2, 0):
        raise ValueError("Unexpected selected pose")
    # Cancel the donor's two southern changes while keeping the new start.
    marks.symmetric_difference_update({(-7, -11), (-7, -9)})
    time = 21608
    verify(goal, marks, x, y, d, time)
    with Path(sys.argv[4]).open("w") as f:
        print(time, x, y, d, len(marks), file=f)
        for a, b in sorted(marks, key=lambda p: p[::-1]):
            print(a, b, file=f)


if __name__ == "__main__":
    main()
