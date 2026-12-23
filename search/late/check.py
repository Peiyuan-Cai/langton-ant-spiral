#!/usr/bin/env python3
"""Count the relaxed square-lap sites and check the last-disagreement lemma."""

import argparse
from pathlib import Path

ORIGIN = (-8, 40, 0)
MOVES = ((0, 1), (1, 0), (0, -1), (-1, 0))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def step(board, head):
    x, y, d = head
    p = x, y
    d = (d + (3 if p in board else 1)) % 4
    board.symmetric_difference_update((p,))
    a, b = MOVES[d]
    return x + a, y + b, d


def back(board, head):
    x, y, d = head
    a, b = MOVES[d]
    p = x - a, y - b
    board.symmetric_difference_update((p,))
    return (*p, (d - (3 if p in board else 1)) % 4)


def f(z):
    return z + (2 if z < 0 else -2)


def partner(p):
    return f(p[0]), f(p[1])


def inverse(points):
    return {
        (x, y)
        for a, b in points
        for x in (a - 2, a + 2)
        for y in (b - 2, b + 2)
        if (f(x), f(y)) == (a, b)
    }


def required(point, first, k):
    for _ in range(k):
        point = partner(point)
    seen = set()
    while point not in seen:
        if point in first:
            return True
        seen.add(point)
        point = partner(point)
    return False


def read(path):
    rows = path.read_text().splitlines()
    require(len(rows) == 86 and all(len(r) == 78 for r in rows), "dimensions")
    require(set("".join(rows)) <= {"X", "."}, "alphabet")
    cells = {
        (j - 38, 46 - i)
        for i, row in enumerate(rows)
        for j, char in enumerate(row)
        if char == "X"
    }
    require(len(cells) == 741, "reference population")
    return cells


def reference_lap(board, start, i):
    h = start
    trace = []
    for _ in range(2488 + 128 * i):
        trace.append((h, h[:2] in board))
        h = step(board, h)
    require(h == (-10 - 2 * i, 42 + 2 * i, 0), "lap endpoint")
    return h, trace


def test_singletons(end, after, trace, released):
    # A single terminal toggle can select each prescribed last disagreement.
    for p in sorted(released):
        h = end
        board = after ^ {p}
        for (x, y, d), bit in reversed(trace):
            h = back(board, h)
            if (x, y) == p:
                require(h == (x, y, d ^ 2), "wrong incoming heading")
                require((p in board) != bit, "wrong reversed color")
                break
            require(h == (x, y, d) and (((x, y) in board) == bit), "earlier divergence")
        else:
            raise ValueError("release outside the first trace")


def test_seed(path, first, released, after, trace):
    header, *rows = path.read_text().splitlines()
    t, x, y, d, n = map(int, header.split())
    b = {tuple(map(int, row.split())) for row in rows}
    require((x, y, d, n, t) == (19, 1, 0, 143, 21430), "use the exported 143.in")
    require(len(b) == len(rows) == n, "seed population")
    p = (-31, -26)
    require(p in released and p not in b, "example site")
    b.add(p)
    h = x, y, d
    delay = t - 4
    for _ in range(delay):
        h = step(b, h)
    require(h == (-6, 38, 0) and h != ORIGIN, "unexpected early pose")
    mismatch = None
    for j, (g, old) in enumerate(trace):
        if (h[:2] in b) != old:
            mismatch = j, h, g
        h = step(b, h)
    require(mismatch == (936, (-30, -26, 0), (-30, -26, 2)), "wrong last disagreement")
    require(h == (-10, 42, 0), "wrong later pose")
    require(not any(required(q, first, 1) for q in b ^ after), "later test failed")
    print("Added (-31,-26) to the 143 seed. The modified board passes at T=23914, k=1.")
    print("The last differing turn at index 936 has reversed incoming heading.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--seed", type=Path, help="optional exported square 143.in")
    args = parser.parse_args()
    reference = read(args.reference)
    h, trace = reference_lap(reference, ORIGIN, 0)
    first = {p[:2] for p, _ in trace}
    released = {p for p in first if not required(p, first, 1)}
    counts = [0, 0, 0]
    for p in released:
        counts[sum(-2 <= z <= 1 for z in p)] += 1
    require(len(first) == 1277 and counts == [472, 32, 0], "wrong core counts")
    print(
        f"First footprint {len(first)}. Released {len(released)}. Core classes {counts}."
    )
    test_singletons(h, reference, trace, released)
    if args.seed:
        test_seed(args.seed, first, released, reference, trace)
    total = set()
    fp = first
    layer = released
    for i in range(8):
        if i:
            h, current = reference_lap(reference, h, i)
            fp = inverse(fp)
            layer = inverse(layer)
            require(fp == {g[:2] for g, _ in current}, "footprint mismatch")
        require(
            layer == {p for p in fp if not required(p, first, i + 1)}, "layer mismatch"
        )
        require(not total & layer, "repeated last read")
        require(len(layer) == 504 + 32 * i, "wrong layer size")
        total.update(layer)
        r = i + 1
        require(len(total) == 16 * r * r + 488 * r, "wrong cumulative size")
        print(f"r={r} last layer={len(layer)} cumulative={len(total)}")


if __name__ == "__main__":
    main()
