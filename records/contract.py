"""Replay two or four compatible local replacements in rotated coordinate frames.

Coordinates u run along a side. Positive v points outward. The two strips
normal to each axis can use different offsets. Only full forward verification
of the reassembled board certifies a contraction.
"""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify import Board, cells, natural, require


def rotate(p, side):
    x, y = p
    return ((x, y), (-y, x), (-x, -y), (y, -x))[side % 4]


def contract(board, delay, lap, data):
    new, t, x, y = reshape(board, delay, lap, lap, data)
    require(x == y, "Expected four sides for a square")
    return new, t, x


def reshape(board, delay, x_laps, y_laps, data):
    """A north/south pair shortens x. An east/west pair shortens y."""
    depth = natural(data["laps"])
    names = ("north", "east", "south", "west")
    axes = set(data) - {"laps"}
    require(axes in (set(names), set(names[::2]), set(names[1::2])), "Incomplete pair")
    dx = depth if "north" in axes else 0
    dy = depth if "east" in axes else 0
    require(0 < depth and dx <= x_laps and dy <= y_laps, "Bad contraction depth")
    h = 2 * depth
    sides = [data.get(label) for label in names]
    # A row [v, a, b] in bends moves the two column limits starting
    # at outward coordinate v. The new limits persist until the next row.
    strips = []
    for record in sides:
        if record is None:
            strips.append([])
            continue
        a, b = record["columns"]
        require(type(a) is int and type(b) is int and a <= b, "Bad strip")
        require(type(record["time_change"]) is int, "Bad time change")
        bands = [(0, a - h, b + h)]
        for v, a, b in record.get("bends", []):
            require(type(v) is int and v > bands[-1][0], "Unordered bends")
            require(type(a) is int and type(b) is int and a <= b, "Bad bend")
            bands.append((v, a - h, b + h))
        strips.append(bands)

    def bounds(side, v):
        for start, lo, hi in reversed(strips[side]):
            if v >= start:
                return lo, hi
        raise ValueError("Unexpected side of the seam")

    def inside(p, side):
        u, v = rotate(p, side)
        if v <= 0 or not strips[side]:
            return False
        lo, hi = bounds(side, v)
        return lo <= u <= hi

    def shift(p, side):
        if not strips[side]:
            return 0
        u, v = rotate(p, side)
        lo, hi = bounds(side, v)
        require(u < lo or u > hi, "Point lies on an ambiguous seam")
        return h if u < lo else -h

    def transport(p):
        x, y = p
        sx = shift(p, 0) if y > 0 else -shift(p, 2)
        sy = shift(p, 3) if x <= 0 else -shift(p, 1)
        return x + sx, y + sy

    marks = set()
    for z in board.black:
        if any(inside(z, s) for s in range(4)):
            continue
        q = transport(z)
        require(q not in marks, "Transported marks collide")
        marks.add(q)
    pos = transport(board.pos)
    for side, record in enumerate(sides):
        if record is None:
            continue
        offset = 2 * (dx if side % 2 else dy)

        def map_changes(name):
            return {rotate((u, v - offset), -side) for u, v in cells(record[name])}

        remove, add = map_changes("remove"), map_changes("add")
        require(remove <= marks and not add & marks, "Inconsistent strip correction")
        marks.difference_update(remove)
        marks.update(add)
        delay += record["time_change"]
    return (
        Board(frozenset(marks), pos, board.heading),
        natural(delay),
        x_laps - dx,
        y_laps - dy,
    )
