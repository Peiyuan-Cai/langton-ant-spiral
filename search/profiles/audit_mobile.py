"""Check a signed-target JSONL record from its original text board.

Usage: python3 audit_mobile.py m1_0.goal signed144.in signed137.history.jsonl [result.in]
Requires only Python 3. The goal is a supplied hypothesis.
"""

from pathlib import Path
import json
import sys


def rows(path):
    return [
        tuple(map(int, line.split())) for line in Path(path).read_text().splitlines()
    ]


def check(marks, t, goal, x, y, heading):
    grid = marks.copy()
    unseen = marks.copy()
    last = 0
    for i in range(t):
        if (x, y) in unseen:
            unseen.remove((x, y))
            last = i + 1
        heading = (heading + (3 if (x, y) in grid else 1)) % 4
        grid.symmetric_difference_update({(x, y)})
        dx, dy = ((0, 1), (1, 0), (0, -1), (-1, 0))[heading]
        x, y = x + dx, y + dy
    if (x, y, heading) != (-6, 40, 0):
        raise ValueError("Pose mismatch")
    if any(((u, v) in grid) != bit for u, v, bit in goal):
        raise ValueError("Protected cell mismatch")
    if any(min(z) < -64 or max(z) >= 64 for z in grid):
        raise ValueError("Final mark outside the finite domain")
    print(
        f"marks {len(marks)}  steps {t}  final {len(grid)}  last {last}  unread {len(unseen)}"
    )


def main():
    header, *goal = rows(sys.argv[1])
    if header != (-6, 40, 0, 12746) or len(goal) != 12746:
        raise ValueError("Invalid goal")
    if len({(x, y) for x, y, bit in goal if bit in (0, 1)}) != len(goal):
        raise ValueError("Duplicate or invalid goal entries")
    (time, x, y, heading, count), *points = rows(sys.argv[2])
    marks = set(points)
    if heading not in range(4) or count != len(marks) or count != len(points):
        raise ValueError("Invalid starting board")
    check(marks, time, goal, x, y, heading)
    for number, line in enumerate(Path(sys.argv[3]).read_text().splitlines(), 1):
        record = json.loads(line)
        deleted = set(map(tuple, record["remove"]))
        added = set(map(tuple, record["add"]))
        if len(deleted) != len(record["remove"]) or len(added) != len(record["add"]):
            raise ValueError(f"Repeated site on line {number}")
        if not deleted.issubset(marks) or not marks.isdisjoint(added):
            raise ValueError(f"Conflicting change on line {number}")
        marks.difference_update(deleted)
        marks.update(added)
        if len(marks) != record["count"]:
            raise ValueError(f"Wrong mark count on line {number}")
        x, y = record.get("pos", [x, y])
        heading = record.get("heading", heading)
        if heading not in range(4):
            raise ValueError(f"Invalid heading on line {number}")
        time = record["steps"]
        if not isinstance(time, int) or not 0 <= time <= 200000:
            raise ValueError(f"Invalid joining time on line {number}")
        check(marks, time, goal, x, y, heading)
    if len(sys.argv) > 4:
        with Path(sys.argv[4]).open("w") as f:
            print(time, x, y, heading, len(marks), file=f)
            for p, q in sorted(marks, key=lambda z: z[::-1]):
                print(p, q, file=f)


if __name__ == "__main__":
    main()
