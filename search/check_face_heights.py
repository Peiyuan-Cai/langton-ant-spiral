"""Finite checks for FACE_HEIGHTS.md, using only Python's standard library."""

from __future__ import annotations

import json
import sys
from collections import Counter
from pathlib import Path

DIR = ((0, 1), (1, 0), (0, -1), (-1, 0))


def require(test, message):
    if not test:
        raise ValueError(message)


def walk(seed: dict) -> tuple:
    black = set(map(tuple, seed['black']))
    p, d = tuple(seed['pos']), seed['heading']
    start = (p, d)
    turns, edges, change = Counter(), Counter(), Counter()
    for _ in range(seed['steps']):
        c = int(p in black)
        before = DIR[d]
        d = (d + 1 + 2 * c) % 4
        after = DIR[d]
        f = tuple(p[i] + min(0, -before[i], after[i]) for i in (0, 1))
        q = (p[0] + after[0], p[1] + after[1])
        turns[p, f] += 1
        edges[tuple(sorted((p, q)))] += 1
        change[p] += 1 - 2 * c
        black.symmetric_difference_update({p})
        p = q
    return start, (p, d), turns, edges, change


def compare(a: dict, b: dict) -> dict:
    start, end, t0, m0, d0 = walk(a)
    start1, end1, t1, m1, d1 = walk(b)
    if (start, end) != (start1, end1):
        raise ValueError('The two walks must share both endpoint poses.')
    (x0, y0), direction = start
    parity = (x0 + y0 + direction) % 2

    def sign(face):
        return 1 if (sum(face) + parity) % 2 else -1

    points = set(d0) | set(d1)
    if not points:
        return {}
    xs, ys = zip(*points)
    x_range = range(min(xs) - 1, max(xs) + 2)
    y_range = range(min(ys) - 1, max(ys) + 2)

    height = Counter()
    for x in x_range:
        h = 0
        for y in y_range:
            edge = ((x, y), (x + 1, y))
            # An eastbound edge has a clockwise face below it.
            h -= sign((x, y - 1)) * (m1[edge] - m0[edge])
            if h:
                height[x, y] = h
        require(h == 0, "A vertical cut has nonzero flux")

    for (p, q) in set(m0) | set(m1):
        x, y = p
        other = (x, y - 1) if q[0] != x else (x - 1, y)
        require(m1[p, q] - m0[p, q] == sign(p) * (height[p] - height[other]), "Edge identity failed")

    inverse = Counter()
    for x in x_range:
        for y in y_range:
            p = x, y
            faces = (p, (x - 1, y), (x, y - 1), (x - 1, y - 1))
            delta = d1[p] - d0[p]
            z, remainder = divmod(delta - sum(height[f] for f in faces), 4)
            require(remainder == 0, "Invalid residue")
            for f in faces:
                require(t1[p, f] - t0[p, f] == sign(f) * (height[f] + z), "Turn count identity failed")
            inverse[p] = (delta - sum(inverse[f] for f in faces[1:])) % 4
            require(inverse[p] == height[p] % 4, "Face height inversion failed")

    require(b['steps'] - a['steps'] == 4 * sum(sign(f) * h for f, h in height.items()), "Length identity failed")
    return dict(height)


def examples() -> None:
    empty = dict(pos=[0, 0], heading=0, black=[], steps=0)
    white = dict(empty, steps=4)
    dark = dict(white, black=[[0, 0], [0, -1], [-1, -1], [-1, 0]])
    require(compare(empty, white) == {(0, -1): 1}, "Clockwise cycle failed")
    require(compare(empty, dark) == {(-1, -1): -1}, "Counterclockwise cycle failed")
    require(compare(dark, white) == {(-1, -1): 1, (0, -1): 1}, "Comparison of unit cycles failed")

    # Repeated endpoint poses in a longer orbit exercise nontrivial z terms.
    seen = {}
    for k in range(601):
        sample = dict(empty, steps=k)
        pose = walk(sample)[1]
        if pose in seen:
            compare(seen[pose], sample)
        else:
            seen[pose] = sample
    print('Face height checks passed.')


if __name__ == '__main__':
    if len(sys.argv) == 1:
        examples()
    elif len(sys.argv) == 3:
        pair = [json.loads(Path(p).read_text()) for p in sys.argv[1:]]
        h = compare(*pair)
        print(f'Face height checks passed on {len(h)} nonzero faces.')
    else:
        raise SystemExit('Usage: python check_face_heights.py [a.json b.json]')
