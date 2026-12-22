"""Generate finite signed comparison masks from the original 741-mark grid.

This module supplies search constraints. An independent check of the final seed
at a supported comparison pose is still required.
"""
import hashlib
import sys
from pathlib import Path

ORIGINAL = "8053e8e55dda5f9c6781414412221ec6cb0046895592ff77f201f7e72bddaa28"
DELTA = ((0, 1), (1, 0), (0, -1), (-1, 0))


def advance(x, y, heading, bit):
    heading = (heading + 1 - 2 * bit) % 4
    dx, dy = DELTA[heading]
    return x + dx, y + dy, heading


def shrink(t, count=1):
    for _ in range(count):
        t += 2 if t < 0 else -2
    return t


def read_reference(path):
    data = Path(path).read_bytes()
    if hashlib.sha256(data).hexdigest() != ORIGINAL:
        raise ValueError("Unexpected reference grid digest")
    grid = data.decode().splitlines()
    black = {(c - 38, 46 - r)
             for r, line in enumerate(grid)
             for c, symbol in enumerate(line) if symbol == "X"}
    paint = set(black)
    foot, turns = set(), []
    x, y, h = -8, 40, 0
    for _ in range(2488):
        p = x, y
        bit = int(p in paint)
        paint.symmetric_difference_update({p})
        foot.add(p)
        turns.append(bit)
        x, y, h = advance(x, y, h, bit)
    if (x, y, h, len(foot)) != (-10, 42, 0, 1277):
        raise ValueError("Reference lap mismatch")
    return black, foot, turns


def make_goal(path, a, b):
    """Return the target pose and required colors in the 128 by 128 search box."""
    if not (-8 <= a <= 8 and -8 <= b <= 8):
        raise ValueError("Unsupported signed pair")
    black, foot, turns = read_reference(path)
    body = turns[:303]
    segment = turns[303:335]
    special = turns[-651:-288]

    def word(i, j):
        return (body + segment * (11 + j) +
                body + segment * (9 + i) +
                body + segment * (9 + j) +
                special + segment * (9 + i))

    if word(0, 0) != turns:
        raise ValueError("Bad decomposition of lap zero")
    start = -8 - 2 * a, 40 + 2 * b, 0
    x, y, heading = start
    first, post = {}, {}
    extra = max(0, -a, -b)
    for layer in range(extra):
        for bit in word(a + layer, b + layer):
            p = x, y
            first.setdefault(p, bit)
            if post.get(p, bit) != bit:
                raise ValueError("Incompatible turn sequence")
            post[p] = bit ^ 1
            x, y, heading = advance(x, y, heading, bit)
    if (x, y, heading) != (-8 - 2 * (a + extra), 40 + 2 * (b + extra), 0):
        raise ValueError("Shifted endpoint mismatch")

    def live(p):
        seen = set()
        while p not in seen:
            if p in foot:
                return True
            seen.add(p)
            p = shrink(p[0]), shrink(p[1])
        return False

    for x in range(-64, 64):
        for y in range(-64, 64):
            p = x, y
            image = shrink(x, a + extra), shrink(y, b + extra)
            if live(image):
                bit = int(image in black)
                if post.get(p, bit) != bit:
                    raise ValueError("Projected target conflicts with turns")
                first.setdefault(p, bit)
    return start, first


def write_goal(path, destination, a, b):
    pose, colors = make_goal(path, a, b)
    with Path(destination).open("w") as f:
        print(*pose, len(colors), file=f)
        for p, bit in sorted(colors.items()):
            print(*p, bit, file=f)


if __name__ == "__main__":
    if len(sys.argv) != 5:
        raise SystemExit("Expected reference.txt a b output.goal")
    write_goal(sys.argv[1], sys.argv[4], int(sys.argv[2]), int(sys.argv[3]))
