"""Check the universal last-read masks and reconstruct every phase cost."""
import argparse
import contextlib
import io
from itertools import product
from pathlib import Path
from rect_examples import Examples, demand, expand
from rect_period import PAIRS, delta, fold, lookup, make_trace
from startup import BOARD, check, undo


def compressed(q, u, v):
    for axis, n in enumerate((u, v)):
        for _ in range(n-2):
            q = fold(q, axis)
    return q, (min(u, 2), min(v, 2))


def releases(tables, trace, u, v):
    tags = ['.'] * len(trace)
    visited = set()
    for i in range(len(trace)-1, -1, -1):
        (q, _), b = trace[i]
        if q not in visited:
            old, pair = compressed(q, u+1, v+1)
            if lookup(tables, pair, old) is None:
                tags[i] = b
            visited.add(q)
    return ''.join(tags)


def ties(calc, u, v, j, goal):
    """Possible equality nodes, using only a superset of legal predecessors."""
    _, trace, x, y = calc.prefix(u-8, v-8)
    first = demand(expand(calc.grid, x, y), trace[j:])
    signatures, sites = [], set()
    nodes = 0

    def search(pose, marks, path):
        nonlocal nodes
        nodes += 1
        check(nodes < 10000, "unexpectedly large equality tree")
        score = 2*(len(marks)-16*(u+v))+len(path)
        if score > goal+6:
            return
        if score <= goal:
            signatures.append((score, path[::-1]))
        prev = undo(pose, "R")
        q = prev[0]
        sites.add(q)
        search(prev, marks-{q}, path+"R")
        # A positive startup attaining equality at 89 must end with R.
        if q not in marks and (j != 89 or path):
            search(undo(pose, "L"), marks|{q}, path+"L")

    search(trace[j][0], first, "")
    if u == 2:
        check(all(b >= 0 and a <= 10 for a, b in sites), "horizontal probe failed")
    if v == 2:
        check(all(b >= 8 for a, b in sites), "vertical probe failed")
    return nodes, len(sites), signatures


def verify(calc, cap):
    check(cap >= 2, "validation needs all nine initial pairs")
    tables = {p: make_trace(calc, p) for p in PAIRS}
    masks = {}
    for u, v in product(range(cap+1), repeat=2):
        trace, cuts, _ = make_trace(calc, (u, v))
        tags = releases(tables, trace, u, v)
        check(tags.count('L') == 148+16*(u+v), "wrong number of released left turns")
        check(tags.count('R') == 100, "wrong number of released right turns")
        for c in range(4):
            i, k, e = cuts[2*c:2*c+3]
            for name, mask in [('A' if c == 3 else 'B', tags[i:k]),
                               ('end', tags[e-32:e])] + [
                                   ('inside', tags[j:j+32]) for j in range(k, e-32, 32)]:
                check(masks.setdefault(name, mask) == mask, "nonuniform release mask")
        n = 485+16*(u+v)
        counts = [n]
        for (_, b), mark in zip(trace, tags):
            n += -1 if b == "L" else int(mark != "R")
            counts.append(n)
        check(n == 517+16*(u+v), "wrong lap increase")
        check(min(counts) == 475+16*(u+v), "wrong phase minimum")
        possible = [j for j, b in enumerate(tags, 1)
                    if b != "." and counts[j]+(b == "R") <= 477+16*(u+v)]
        check(possible == [89] and tags[88] == "L", "unexpected tied mismatch")
        check([j for j, a in enumerate(counts) if a == min(counts)] == [89, 108],
              "wrong minimizing phases")
    for name, mask in masks.items():
        print(name, len(mask), "letters")
        for b in "LR":
            print(" ", b, [i for i, v in enumerate(mask) if v == b])
    changed = [j for j in range(32) if masks["end"][j] != masks["inside"][j]]
    check(changed == [16, 26, 27], "unexpected differing offsets")
    # In the penultimate V of the enlarged side, these three sites
    # must lie on the rear half at the smallest growth index.
    trace, cuts, _ = make_trace(calc, (3, 3))
    margins = []
    for c in range(4):
        e = cuts[2*c+2]
        axis = 1-c%2

        def margin(z):
            a = delta(z, axis)
            return a if c in (1, 2) else -1-a

        margins.append(min(margin(trace[e-64+j][0][0]) for j in changed))
    check(margins == [2, 1, 0, 2], "wrong rear margins")
    for u, v in PAIRS:
        check(ties(calc, u, v, 0, 969) == (70, 20, [(969, "R")]),
              "unexpected entrance equality")
        check(ties(calc, u, v, 89, 950) == (58, 16, [(950, ""), (950, "RR")]),
              "unexpected unrestricted equality")
    print("Entrance equality only at T=1 (R)")
    print("Phase equality only at T=0 (89,108) and T=2 (89, RR)")
    print("Distinct connector offsets", changed)
    print("Minimum distances inside the rear half", margins)
    print("Checked", (cap+1)**2, "pairs")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--board", type=Path, default=BOARD)
    ap.add_argument("--cap", type=int, default=2)
    args = ap.parse_args()
    with contextlib.redirect_stdout(io.StringIO()):
        calc = Examples(args.board)
    verify(calc, args.cap)
