"""Check row and column charges, then certify scalar and charged startup bounds.

This is a finite verification for the signed grammar, using the interval
inequality for 11 B + 4 I. See CHARGES.md for the infinite argument.
"""
import argparse
import contextlib
import io
from collections import Counter
from functools import lru_cache
from pathlib import Path

from rect_examples import Examples, demand, entrance, expand
from rect_period import PAIRS, lookup, make_trace
from release_masks import compressed
from startup import BOARD, advance, check, undo


def sign(a):
    return -1 if a & 1 else 1


def potential(pose, row):
    (x, y), d = pose
    return 2*(y >= row) + (y == row)*(sign(x)*d - 2*(d % 2 == 0))


def rotate(pose):
    (x, y), d = pose
    return (-y, x), (d-1) % 4


def check_potential():
    for x in (0, 1):
        for d in range(4):
            p = (x, 0), d
            for c in "RL":
                q = advance(p, c)
                for i in range(-2, 3):
                    delta = sign(x)*(1 if c == "R" else -1)*(i == 0)
                    check((potential(q, i)-potential(p, i)-delta) % 4 == 0,
                          "incorrect one-step charge")


@lru_cache(maxsize=8192)
def costs(discounts):
    # Pay 11 for a mark of either sign, or handle a specified free
    # terminal site at its own price. Every entry is a residue class.
    a = (0, 11, 22, 11)
    for s, price in discounts:
        a = tuple(min(v, price + a[(r+s) % 4]) for r, v in enumerate(a))
    return a


def lines(charges, discounts, end):
    """Minimum row total by initial heading and initial ordinate parity."""
    (x, y), d = end
    axis = (x+y-d) % 2
    support = [y, *charges, *discounts]
    rows = range(min(support)-2, max(support)+3)
    tables = [costs(tuple(discounts.get(i, ()))) for i in rows]
    residues = [charges[i]-potential(end, i) for i in rows]
    best = [float("inf")]*8
    left = 0
    right = sum(a[r % 4] for a, r in zip(tables, residues))
    for i, a, r in zip(rows, tables, residues):
        right -= a[r % 4]
        for heading in range(4):
            start = (axis+heading-i, i), heading
            j = 2*heading+i % 2
            candidate = left + right + a[(r+potential(start, i)) % 4]
            if candidate < best[j]:
                best[j] = candidate
        left += a[(r+2) % 4]
    return best


def neighbors(q):
    x, y = q
    return (x+1, y), (x-1, y), (x, y+1), (x, y-1)


class Lap:
    def __init__(self, calc, tables, u, v):
        self.u, self.v = u, v
        _, trace, x, y = calc.prefix(u-8, v-8)
        self.trace = make_trace(calc, (u, v))[0]
        check(trace[:len(self.trace)] == self.trace, "lap trace mismatch")
        self.dark = demand(expand(calc.grid, x, y), trace[len(self.trace):])
        self.rows, self.cols = Counter(), Counter()
        self.isolated, self.seen = set(), set()
        self.adjacent = Counter()
        self.stats = Counter()

        @lru_cache(None)
        def later(q):
            z, pair = compressed(q, u+1, v+1)
            return lookup(tables, pair, z) is not None

        self.later = later
        for q in self.dark:
            a, b = q
            self.rows[b] += sign(a)
            self.cols[a] += sign(b)
            if self.dark.isdisjoint(neighbors(q)):
                self.isolated.add(q)
                self.adjacent.update(neighbors(q))
        self.heavy = {q for q, k in self.adjacent.items() if k >= 3}

    def known(self, q):
        return q in self.seen or self.later(q)

    def flip(self, q):
        """Toggle one demanded color and update the four-neighbor counts."""
        x, y = q
        change = -1 if q in self.dark else 1
        self.rows[y] += sign(x)*change
        self.cols[x] += sign(y)*change
        self.dark.symmetric_difference_update({q})
        for z in (q,) + neighbors(q):
            old = z in self.isolated
            new = z in self.dark and self.dark.isdisjoint(neighbors(z))
            if old == new:
                continue
            self.isolated.symmetric_difference_update({z})
            for r in neighbors(z):
                self.adjacent[r] += 1 if new else -1
                if self.adjacent[r] >= 3:
                    self.heavy.add(r)
                else:
                    self.heavy.discard(r)

    def weight(self):
        return 11*len(self.dark) + 4*len(self.isolated)

    def scalar(self):
        return self.weight() - sum(4*self.adjacent[q]-11 for q in self.heavy
                                    if not self.known(q))

    def charged(self, pose):
        self.stats["charge checks"] += 1
        wr, wc = {}, {}
        for q, count in self.adjacent.items():
            if count and not self.known(q):
                x, y = q
                price = 11-4*count
                wr.setdefault(y, []).append((sign(x), price))
                wc.setdefault(x, []).append((sign(y), price))
        a = lines(self.rows, wr, pose)
        b = lines(self.cols, wc, rotate(pose))
        (x, y), d = pose
        axis = (x+y-d) % 2
        extra = min(max(a[2*h+i], b[2*((h-1) % 4)+(h+axis-i) % 2])
                    for h in range(4) for i in (0, 1))
        return self.weight()+extra

    def verify(self, goals):
        unconditional, small, charged, cutoff = goals

        def search(pose, depth, test_charge=True, force=None):
            self.stats["nodes"] += 1
            self.stats["depth"] = max(self.stats["depth"], depth)
            n = len(self.dark)
            if 11*n+5*depth >= charged+40:
                return
            base = self.scalar()+5*depth
            check(base >= unconditional, "failed unconditional immediate bound")
            check(n > cutoff or base >= small, "failed small-start immediate bound")
            check(base + 11*n >= charged, "failed charged immediate bound")
            if test_charge:
                test_charge = (base < charged+40 and
                               self.charged(pose)+5*depth < charged+40)
            if base >= small+40 and not test_charge:
                return
            q = undo(pose, "R")[0]
            free = not self.known(q)
            check(force is None or free, "unreleased forced opposite")
            if free:
                self.seen.add(q)
                turns = force if force is not None else "RL"
            else:
                turns = "R" if q in self.dark else "L"
            for c in turns:
                change = (c == "L") != (q in self.dark)
                if change:
                    self.flip(q)
                search(undo(pose, c), depth+1, test_charge)
                if change:
                    self.flip(q)
            if free:
                self.seen.remove(q)

        pose = entrance(self.u-7, self.v-7)
        for prev, c in reversed(self.trace):
            q = prev[0]
            if not self.known(q):
                self.stats["releases"] += 1
                search(pose, 0, force="R" if c == "L" else "L")
            else:
                # T=0 is possible here. With T>0 a matching predecessor
                # slides the cut earlier, and a disagreement is impossible.
                check(self.scalar() >= unconditional, "failed phase bound")
                check(len(self.dark) > cutoff and 22*len(self.dark) >= charged,
                      "failed direct phase bounds")
            self.seen.add(q)
            if (c == "L") != (q in self.dark):
                self.flip(q)
            pose = prev
        search(pose, 0)
        check(len(self.dark) == 485+16*(self.u+self.v), "wrong entrance demand")
        check(self.stats["releases"] == 248+16*(self.u+self.v), "release count")
        print((self.u, self.v), dict(self.stats), flush=True)


def equality(calc, axis, goal):
    data = calc.startup(axis, axis, 89, "RR")
    dark = set(data["black"])
    isolated = sum(dark.isdisjoint(neighbors(q)) for q in dark)
    check(isolated == 77 and 11*len(dark)+4*isolated+10 == goal,
          "wrong two-turn equality witness")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--board", type=Path, default=BOARD)
    ap.add_argument("--only", choices=("signed", "original"))
    args = ap.parse_args()
    check_potential()
    with contextlib.redirect_stdout(io.StringIO()):
        calc = Examples(args.board)
    tables = {p: make_trace(calc, p) for p in PAIRS}
    if args.only != "original":
        goals = (5532, 5700, 5888, 472)
        equality(calc, -8, goals[0])
        check(11*(475+16*4) >= goals[2]+40, "more signed laps needed")
        for s in range(4):
            for u in range(s+1):
                Lap(calc, tables, u, s-u).verify(goals)
        print("Signed bounds", goals)
    if args.only != "signed":
        goals = (8348, 8520, 8896, 728)
        equality(calc, 0, goals[0])
        check(11*(731+32*3) >= goals[2]+40, "more original laps needed")
        for k in range(3):
            Lap(calc, tables, 8+k, 8+k).verify(goals)
        print("Original bounds", goals)


if __name__ == "__main__":
    main()
