"""Replay four compatible local replacements in rotated coordinate frames.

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
    depth = natural(data["laps"])
    require(0 < depth <= lap, "Bad contraction depth")
    h = 2 * depth
    sides = [data[label] for label in ("north", "east", "south", "west")]
    # A row [v, a, b] in bends moves the two column limits starting
    # at outward coordinate v. The new limits persist until the next row.
    strips = []
    for record in sides:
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
        if v <= 0:
            return False
        lo, hi = bounds(side, v)
        return lo <= u <= hi

    def shift(p, side):
        u, v = rotate(p, side)
        lo, hi = bounds(side, v)
        require(u < lo or u > hi, "Point lies on an ambiguous seam")
        return h if u < lo else -h

    def transport(p):
        x, y = p
        dx = shift(p, 0) if y > 0 else -shift(p, 2)
        dy = shift(p, 3) if x <= 0 else -shift(p, 1)
        return x + dx, y + dy

    marks = set()
    for z in board.black:
        if any(inside(z, s) for s in range(4)):
            continue
        q = transport(z)
        require(q not in marks, "Transported marks collide")
        marks.add(q)
    pos = transport(board.pos)
    for side, record in enumerate(sides):
        def map_changes(name):
            return {rotate((u, v - h), -side) for u, v in cells(record[name])}

        remove, add = map_changes("remove"), map_changes("add")
        require(remove <= marks and not add & marks, "Inconsistent strip correction")
        marks.difference_update(remove)
        marks.update(add)
        delay += record["time_change"]
    return Board(frozenset(marks), pos, board.heading), natural(delay), lap - depth
