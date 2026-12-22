"""Independently check the southern 137-to-135 edit using Python sets."""
from pathlib import Path
import sys


def read(path):
    return [tuple(map(int, row.split())) for row in Path(path).read_text().splitlines()]


def interior(p):
    x, y = p
    return -8 <= x <= 1 and -21 <= y <= -16


def replay(path, end, goal):
    (steps, x, y, d, count), *marks = read(path)
    if (x, y, d) != (18, 2, 0) or len(marks) != count or len(set(marks)) != count:
        raise ValueError(f"Invalid start in {path}")
    black = set(marks)
    exterior = []
    for _ in range(steps):
        p = x, y
        color = p in black
        if not interior(p):
            exterior.append((x, y, d, color))
        d = (d + (-1 if color else 1)) % 4
        black.symmetric_difference_update({p})
        dx, dy = ((0, 1), (1, 0), (0, -1), (-1, 0))[d]
        x, y = x + dx, y + dy
    if (x, y, d) != end or any(((a, b) in black) != bit for a, b, bit in goal):
        raise ValueError(f"Goal mismatch in {path}")
    if any(min(z) < -64 or max(z) >= 64 for z in black):
        raise ValueError("Final mark outside the table domain")
    print(f"marks {count}  steps {steps}  exterior {len(exterior)}  final {len(black)}")
    return set(marks), exterior


def main():
    (x, y, d, n), *goal = read(sys.argv[1])
    if (x, y, d, n) != (-4, 40, 0, 13011) or len(goal) != n:
        raise ValueError("Unexpected goal")
    if len({(a, b) for a, b, bit in goal if bit in (0, 1)}) != n:
        raise ValueError("Repeated or malformed goal site")
    candidate = sys.argv[3]
    parent, first = replay(sys.argv[2], (x, y, d), goal)
    child, second = replay(candidate, (x, y, d), goal)
    if (len(parent), len(child)) != (137, 135) or first != second:
        raise ValueError("Wrong count or different exterior transcript")
    if not all(map(interior, parent ^ child)):
        raise ValueError("Initial edit escaped the rectangle")
    print("Removed", sorted(parent - child))
    print("Added", sorted(child - parent))


if __name__ == "__main__":
    main()
