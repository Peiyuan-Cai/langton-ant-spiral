"""Nine-state period reduction for all starting pairs in the signed grammar.

Only the corner and connector words are taken from the original walk.
The nine entrance boards are generated directly from future first reads.
No simulation of the eight laps to the original checkpoint is required.
"""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path

from rect_examples import Examples, entrance
from rect_frontier import tree
from startup import BOARD, advance, check, check_growth, step, undo

PAIRS = tuple(product(range(3), repeat=2))


def cut(q, axis):
    x, y = q
    return (-8 if y < 0 else 9) if axis == 0 else (10 if x < 0 else -8)


def delta(q, axis):
    return q[axis] - cut(q, axis)


def strip(q, axis):
    return -2 <= delta(q, axis) <= 1


def shift(q, axis, amount):
    x, y = q
    return (x+amount, y) if axis == 0 else (x, y+amount)


def fold(q, axis):
    return shift(q, axis, 2 if delta(q, axis) < 0 else -2)


def roll(pair):
    return tuple(min(2, n+1) for n in pair)


def project(pair, q):
    for a in range(2):
        if pair[a] == 2:
            q = fold(q, a)
    return q


def inverse(pair, marks):
    for a in (1, 0):
        if pair[a] == 2:
            marks = {z for q in marks for s in (-2, 2)
                     if fold(z := shift(q, a, s), a) == q}
    return marks


def fans(pair, marks):
    for a in range(2):
        if pair[a] == 2:
            check(sum(strip(q, a) for q in marks) == 16, "wrong strip count")
    if pair == (2, 2):
        for x, y in marks:
            # For either horizontal strip, a vertical inverse must be
            # unique and may not change the sign of the ordinate.
            check(not (-10 <= x <= -7 and 0 <= y < 12), "unstable left strip")
            check(not (7 <= x <= 10 and -10 <= y < 0), "unstable right strip")


def make_trace(calc, pair):
    x, y = (n-8 for n in pair)
    word = calc.word(x, y)
    pose = entrance(x, y)
    trace, first = [], {}
    for c in word:
        trace.append((pose, c))
        first.setdefault(pose[0], c)
        pose = advance(pose, c)
    check(pose == entrance(x+1, y+1), "wrong endpoint")
    cuts = [0]
    for block, count in zip((303, 303, 303, 363), (11+y, 9+x, 9+y, 9+x)):
        cuts += [cuts[-1]+block, cuts[-1]+block+32*count]
    check(cuts[-1] == len(trace), "wrong duration")
    return trace, cuts, first


def lookup(tables, pair, q):
    seen = set()
    while (pair, q) not in seen:
        seen.add((pair, q))
        letter = tables[pair][2].get(q)
        if letter is not None:
            return letter
        pair, q = roll(pair), project(pair, q)
    return None


def check_pair(tables, boards, pair):
    trace, cuts, _ = tables[pair]
    black = boards[pair]
    x, y = (n-8 for n in pair)
    h = 16*sum(pair)
    target = 485 + h
    check(len(black) == target, "wrong entrance size")

    # Check one whole lap and the exact required set at its endpoint.
    now, pose = black.copy(), entrance(x, y)
    for p, turn in trace:
        check(pose == p, "mismatched pose")
        pose, c = step(now, pose)
        check(c == turn, "mismatched turn")
    endpoint = inverse(pair, boards[roll(pair)])
    check(endpoint <= now, "missing black mark at next entrance")
    check(len(now-endpoint) == 100, "wrong surplus")
    for q in now-endpoint:
        check(lookup(tables, roll(pair), project(pair, q)) is None,
              "surplus mark will be read")
    # Each marked site was chosen only after a witnessed future L.
    check(all(lookup(tables, pair, q) == "L" for q in black), "unwitnessed mark")

    sizes = [0]*(len(trace)+1)
    need = endpoint.copy()
    counts, probes = Counter(), set()
    for i in reversed(range(len(trace)+1)):
        if i < len(trace):
            p, c = trace[i]
            if c == "L":
                check(p[0] not in need, "L cannot leave a required mark")
                need.add(p[0])
            else:
                need.discard(p[0])
        sizes[i] = len(need)-h
        if i in cuts:
            fans(pair, need)
        if sizes[i] < 478:
            check(i < 303, "unexpected low phase")
            tree(trace[i][0], need, x, y, 1462, counts, probes)
        if i == 89:
            cheapest = need.copy()
    check(need == black, "backward closure failed")
    check([sizes[i] for i in cuts] == [485, 493, 493, 501, 501, 509, 509, 517, 517],
          "incorrect boundary populations")
    check(min(sizes) == 475 and [i for i, m in enumerate(sizes) if m == 475] == [89, 108],
          "wrong minimum phases")
    check(sum(counts.values()) == 590 and max(counts) == 16, "wrong phase trees")
    check(len(probes) == 56, "wrong phase probe set")
    counts = Counter()
    tree(trace[0][0], need, x, y, 1481, counts, probes)
    check(sum(counts.values()) == 49 and max(counts) == 13, "wrong entrance tree")

    first = undo(trace[0][0], "R")
    q = undo(trace[89][0], "R")
    r = undo(q, "R")
    check(first[0] in need and q[0] not in cheapest and r[0] in cheapest,
          "wrong one- or two-turn witness")
    check(all(p[0] != q[0] for p, _ in trace[89:]), "RR surplus encountered locally")
    check(lookup(tables, roll(pair), project(pair, q[0])) is None, "RR surplus encountered later")
    # The probes were normalized to the original northwest corner.
    for a, b in probes:
        z = a-2*x, b+2*y
        if pair[0] == 2:
            check(z[0] <= 6 and z[1] >= 0, "ambiguous horizontal probe")
        if pair[1] == 2:
            check(z[1] >= 12, "ambiguous vertical probe")
    print(f"{(x,y)}  {len(trace)} turns  {target} entrance  {min(sizes)+h} minimum")


def check_period(calc):
    tables = {p: make_trace(calc, p) for p in PAIRS}
    # A finite proposal is enough. Closure below detects any omission
    # of a required black site, including beyond the sampled square.
    box = tuple(product(range(-42, 43), repeat=2))
    boards = {p: {q for q in box if lookup(tables, p, q) == "L"} for p in PAIRS}
    for p in PAIRS:
        check_pair(tables, boards, p)
    print("Nine transitions closed, with all surplus sites permanently unseen.")
    print("All phase and startup costs follow by the geometric comparison.")
    return tables, boards


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--board", type=Path, default=BOARD)
    args = ap.parse_args()
    check_growth()
    check_period(Examples(args.board))
