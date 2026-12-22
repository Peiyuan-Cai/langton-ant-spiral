"""Finite checks for the synchronization costs in RECT_OPTIMAL.md.

No parameters of the rectangular expansion are enumerated. All the
relevant comparisons reduce to the reference lap and a local tree.
"""
import argparse
from collections import Counter
from pathlib import Path

from startup import (BOARD, LANE, check, check_growth, clock, forward,
                     partner, step, undo)

CUTS = (0, 303, 655, 958, 1246, 1549, 1837, 2200, 2488)


def nw(z):
    return z[0] <= -3 and z[1] >= 3


def local_tree(pose, marks, target, counts, probes, depth=0):
    counts[depth] += 1
    slack = 2 * len(marks) + depth - target
    check(slack >= 0, "negative slack at a predecessor node")
    if slack >= 6:
        return
    check(depth < 16, "inconclusive predecessor search")
    prior = undo(pose, "R")
    q = prior[0]
    probes.add(q)
    check(nw(q), "a predecessor probe leaves the northwest quadrant")
    local_tree(prior, marks - {q}, target, counts, probes, depth + 1)
    if q not in marks:
        local_tree(undo(pose, "L"), marks | {q}, target, counts, probes, depth + 1)


def strips(marks):
    cols = {z for z in marks if -2 <= z[0] <= 1}
    rows = {z for z in marks if -2 <= z[1] <= 1}
    check((len(cols), len(rows)) == (16, 16), "incorrect strip counts")
    check(cols.isdisjoint(rows), "nonempty central intersection")


def sweep(trace, masks):
    end = clock(1)
    check(end == CUTS[-1], "unexpected base lap duration")
    marks = masks[1].copy()
    sizes = [len(marks)] * (1 + end)
    counts, probes, low = Counter(), set(), []
    for i in reversed(range(end)):
        pose, turn = trace[i]
        q = pose[0]
        if turn == "L":
            check(q not in marks, "an L leaves its site white")
            marks.add(q)
        else:
            marks.discard(q)
        sizes[i] = len(marks)
        if i in CUTS[:-1]:
            strips(marks)
        if i == 89:
            best = marks.copy()
        if sizes[i] < 734:
            check(i < CUTS[1], "small count outside the northwest block")
            low.append(i)
            local_tree(pose, marks, 1462, counts, probes)
    check(marks == masks[0], "wrong lap-zero demand")
    minima = [min(sizes[a:b + 1]) for a, b in zip(CUTS, CUTS[1:])]
    check(minima == [731, 748, 739, 756, 747, 764, 755, 772],
          "wrong block minima")
    check([i for i, n in enumerate(sizes) if n == 731] == [89, 108],
          "wrong minimizers")
    check((len(low), min(low), max(low)) == (28, 83, 118),
          "unexpected low phases")
    check((sum(counts.values()), max(counts), len(probes)) == (590, 16, 56),
          "unexpected phase tree")
    print("Block boundaries", [sizes[i] for i in CUTS])
    print("Block minima", minima)
    print("Phase trees", len(low), "roots,", sum(counts.values()), "nodes,",
          len(probes), "probe sites, depth", max(counts))
    counts, probes = Counter(), set()
    local_tree(trace[0][0], marks, 1481, counts, probes)
    check((sum(counts.values()), max(counts), len(probes)) == (49, 13, 14),
          "unexpected boundary tree")
    print("Boundary tree", sum(counts.values()), "nodes,", len(probes),
          "probe sites, depth", max(counts))
    return best


def witness(trace, footprint, offset, live, prefix, target):
    pose = trace[offset][0]
    earlier = live.copy()
    for turn in reversed(prefix):
        pose = undo(pose, turn)
        check(nw(pose[0]), "a witness probe is outside the northwest block")
        earlier.discard(pose[0])
    check(2 * len(earlier) + len(prefix) == target, "witness cost")
    state, marked = pose, earlier.copy()
    for expected in prefix:
        state, actual = step(marked, state)
        check(actual == expected, "witness prefix turn")
    check(state == trace[offset][0] and live <= marked, "witness join")
    for q in marked - live:
        check(all(p[0] != q for p, _ in trace[offset:clock(1)]),
              "extra mark seen before lap one")
        seen = set()
        y = partner(q)
        while y not in seen:
            check(y not in footprint, "extra mark seen in a later lap")
            seen.add(y)
            y = partner(y)
    print("Witness at offset", offset, "with", len(earlier),
          "base cells, paper pose", pose, "and prefix", prefix)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--board", type=Path, default=BOARD)
    args = ap.parse_args()
    check_growth()
    trace, footprint, _, masks = forward(args.board)
    for index in (1, 3, 5, 7):
        word = "".join(turn for _, turn in trace[CUTS[index]:CUTS[index + 1]])
        check(word == LANE * (11 if index == 1 else 9), "wrong lane")
    best = sweep(trace, masks)
    witness(trace, footprint, 89, best, "RR", 1462)
    witness(trace, footprint, 0, masks[0], "R", 1481)
    print("All finite checks passed. See RECT_OPTIMAL.md for the proof.")


if __name__ == "__main__":
    main()
