"""Check the finite cases in the signed-parameter frontier proof.

All 81 pairs in [-8,0]^2 are tested. Positive rays are handled in
FRONTIER.md by lifting ordered lists along the unbounded direction.
"""
import argparse
from collections import Counter
from pathlib import Path

from rect_examples import Examples, entrance, expand, guard
from rect_optimal import local_tree
from startup import BOARD, advance, check, check_growth, undo

BAD = "RLLRLRRRRLLLLRLRRRRLRLLLLRRRRLRRRRLRLLRRR"


def check_obstruction(calc):
    for a in (calc.a, calc.b):
        for b in (calc.a, calc.b):
            check(a[-16:] + b[:25] == BAD, "wrong corner factor")
    for heading in range(4):
        p = ((0, 0), heading)
        reads = []
        for i, turn in enumerate(BAD):
            if p[0] == (0, 0):
                reads.append((i, turn))
            p = advance(p, turn)
        check(reads == [(0, "R"), (40, "R")], "missing flip contradiction")
    print("All four adjacent corner pairs contain the 41-turn obstruction.")


def translate(q, x, y):
    return q[0] + 2*x, q[1] - 2*y


def tree(p, marks, x, y, goal, counts, probes):
    # Undo the northwest translation so that the probe test is identical
    # for all base cases. The total number of cells is unchanged here.
    head = translate(p[0], x, y), p[1]
    live = {translate(q, x, y) for q in marks}
    local_tree(head, live, goal + 32*(x+y), counts, probes)


def pair(calc, x, y):
    word, trace, u, v = calc.prefix(x, y)
    h = 16*(x+y)
    west = 303 + 32*(11+y)
    south = west + 303 + 32*(9+x)
    east = south + 303 + 32*(9+y)
    end = east + 363 + 32*(9+x)
    cuts = (0, 303, west, west+303, south, south+303, east, east+363, end)
    check(end == len(calc.word(x, y)), "wrong split")
    counts, probes = Counter(), set()
    marks = expand(calc.grid, u, v)
    sizes = [0] * (end+1)
    cheapest = None
    for i in reversed(range(len(trace)+1)):
        if i < len(trace):
            p, turn = trace[i]
            q = p[0]
            if turn == "L":
                check(q not in marks, "a prescribed L leaves a white site")
                marks.add(q)
            else:
                marks.discard(q)
        if i > end:
            continue
        sizes[i] = len(marks) - h
        if i in cuts:
            for axis, n in enumerate((x, y)):
                if n == 0:
                    band = sum(-2 <= z[axis] <= 1 for z in marks)
                    check(band == 16, "wrong strip count for the unbounded ray")
        if sizes[i] < 734:
            check(i < cuts[1], "small phase outside northwest corner")
            tree(trace[i][0], marks, x, y, 1462, counts, probes)
        if i == 89:
            cheapest = marks.copy()
    check([sizes[i] for i in cuts] == [741, 749, 749, 757, 757, 765, 765, 773, 773],
          "unexpected boundary costs")
    check(min(sizes) == 731 and [i for i, n in enumerate(sizes) if n == 731] == [89, 108],
          "unexpected minimizers")
    check(sum(s < 734 for s in sizes) == 28, "unexpected number of small phases")
    check((sum(counts.values()), max(counts), len(probes)) == (590, 16, 56),
          "different arbitrary-phase tree")
    counts, probes = Counter(), set()
    tree(entrance(x, y), marks, x, y, 1481, counts, probes)
    check((sum(counts.values()), max(counts), len(probes)) == (49, 13, 14),
          "different boundary tree")
    calc.check_join(marks, entrance(x, y), word, u, v)
    prior = undo(entrance(x, y), "R")
    check(prior[0] in marks, "missing one-turn witness")
    q = undo(trace[89][0], "R")
    r = undo(q, "R")
    check(translate(q[0], x, y) == (-16, 38) and translate(r[0], x, y) == (-16, 39),
          "wrong two-turn pose")
    check(q[0] not in cheapest and r[0] in cheapest, "missing two-turn witness")
    check(all(p[0] != q[0] for p, _ in trace[89:]), "extra site seen in prefix")
    guard({q[0]}, u, v, calc.footprint)
    return len(marks), len(cheapest)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--board", type=Path, default=BOARD)
    args = parser.parse_args()
    check_growth()
    calc = Examples(args.board)
    check_obstruction(calc)
    totals = {}
    for x in range(-8, 1):
        for y in range(-8, 1):
            totals[x, y] = pair(calc, x, y)
    check(min(totals.values()) == (485, 475), "wrong signed minima")
    print("81 signed pairs passed replay, guard, strip counts, costs and both startup trees.")
    print("Global grammar minima at (-8,-8): 485 at entrance, 475 over all phases.")
    print("Allowing two preliminary turns lowers the latter minimum to 474.")
    print("The proof and its restricted scope are in FRONTIER.md.")


if __name__ == "__main__":
    main()
