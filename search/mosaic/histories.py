#!/usr/bin/env python3
"""Exhaust all cell-by-cell history assignments from the two square 144 donors."""

import argparse
from collections import Counter, defaultdict
from pathlib import Path
from fusion import END, SOUTH_EDITS, START, read, require, save

MOVES = ((0, 1), (1, 0), (0, -1), (-1, 0))


def walk(initial, time):
    """A local record stores the incoming heading and the next pose."""
    x, y, d = START
    board = initial.copy()
    words = defaultdict(list)
    edges = Counter()
    for _ in range(time):
        p = x, y
        incoming = d
        d = (d + (3 if p in board else 1)) % 4
        board.symmetric_difference_update((p,))
        dx, dy = MOVES[d]
        x, y = x + dx, y + dy
        words[p].append((incoming, (x, y), d))
        edges[p, (x, y)] += 1
    require((x, y, d) == END, "wrong donor endpoint")
    require(initial <= set(words), "unused initial mark in donor")
    return words, edges


def components(a, b, left, right):
    """Join the endpoints of every unequal-count edge."""
    vertices = set(a) | set(b)
    stack = {p for p in vertices if a[p] != b[p]}
    adjacent = defaultdict(set)
    for p, q in set(left) | set(right):
        if left[p, q] != right[p, q]:
            require(p in stack and q in stack, "endpoint not variable")
            adjacent[p].add(q)
            adjacent[q].add(p)
    parts = []
    while stack:
        group = [stack.pop()]
        for p in group:
            for q in adjacent[p]:
                if q in stack:
                    stack.remove(q)
                    group.append(q)
        parts.append(sorted(group))
    return sorted(parts, key=lambda group: (-len(group), group))


def fits(labels, duration):
    """Consume each chosen word in order from the common start."""
    used = [0] * len(labels)
    p, d = 0, START[2]
    for _ in range(duration):
        row = labels[p]
        i = used[p]
        if i == len(row) or row[i][0] != d:
            return False
        used[p] += 1
        _, p, d = row[i]
    # Exactly the sum of all list lengths was consumed, without any overrun.
    return (p, d) == (1, END[2])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "records", type=Path, help="directory from records/check.py --export"
    )
    parser.add_argument("out", type=Path, help="directory for minimum-cost boards")
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    north = read(args.records / "144.in", (144, 21102))
    south = read(args.records / "145.in", (145, 20586)) ^ SOUTH_EDITS
    require(len(south) == 144, "wrong alternate population")
    a, left = walk(north, 21102)
    b, right = walk(south, 20914)
    groups = components(a, b, left, right)
    changes = [set(g) & (north ^ south) for g in groups]
    require(set.union(*changes) == north ^ south, "lost initial edit")
    costs = [len(q - north) - len(q & north) for q in changes]
    print("Component sizes", list(map(len, groups)))
    print("Changes in population", costs)
    require(list(map(len, groups)) == [297, 249, 23, 7, 1, 1, 1, 1], "wrong components")

    first, last = START[:2], END[:2]
    sites = [first, last] + sorted((set(a) | set(b)) - {first, last})
    index = {p: i for i, p in enumerate(sites)}

    def encode(words):
        return [[(d, index[q], h) for d, q, h in words[p]] for p in sites]

    original, alternate = encode(a), encode(b)
    accepted = Counter()
    records = []
    for mask in range(1 << len(groups)):
        labels = original.copy()
        initial = north.copy()
        duration = 21102
        for i, group in enumerate(groups):
            if mask & (1 << i):
                initial ^= changes[i]
                for p in group:
                    j = index[p]
                    duration += len(alternate[j]) - len(original[j])
                    labels[j] = alternate[j]
        if fits(labels, duration):
            accepted[len(initial)] += 1
            records.append((len(initial), duration, mask, initial))
    require(records, "missing input boards")
    minimum = min(accepted)
    print(
        f"Checked {1 << len(groups)} assignments. Legal costs {dict(sorted(accepted.items()))}"
    )
    for n, t, mask, initial in sorted(records):
        if n == minimum:
            path = args.out / f"history-{n}-{t}.in"
            save(path, t, initial)
            print(f"Minimum {n}, steps {t}, donor mask {mask:08b}")


if __name__ == "__main__":
    main()
