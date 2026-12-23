"""Find the earliest signed synchronization and enumerate possible last mismatches.

A released site has no further reads in the infinite prescribed suffix.
Only turns, first positions and finite guard tests are used. The terminal
checkpoint may itself be signed. JSON exports always point to a verified
ordinary checkpoint with nonnegative parameters.
"""
import argparse
import bisect
import contextlib
import csv
import io
import json
from pathlib import Path

from rect_examples import Examples, entrance, expand, guard, pull
from startup import BOARD, advance, check, partner, step, undo


def clock(x, y):
    """Time at signed entrance (x,y), up to a common additive constant."""
    s = x + y + 16
    return 700*s + 16*s*s


def base(d):
    return max(d, 0)-8, max(-d, 0)-8


def future(z, x, y, footprint):
    """Read eventually, starting at the ordinary entrance (x,y)."""
    q = (pull(z[0], x), pull(z[1], y))
    seen = set()
    while q not in seen:
        if q in footprint:
            return True
        seen.add(q)
        q = partner(q)
    return False


def load(path):
    raw = path.read_text(encoding="utf-8")
    if raw.lstrip().startswith("{"):
        js = json.loads(raw)
        pos, heading, t = tuple(js["pos"]), js["heading"], js["steps"]
        coords = [tuple(q) for q in js["black"]]
        x, y = js.get("x", js.get("k")), js.get("y", js.get("k"))
    else:
        rows = [tuple(map(int, row.split())) for row in raw.splitlines() if row.strip()]
        (t, a, b, heading, n), *coords = rows
        check(n == len(coords), "wrong seed cardinality in header")
        x, y, pos = None, None, (a, b)
    for q in [pos] + coords:
        check(len(q) == 2 and all(type(a) is int for a in q), "bad coordinates")
    check(type(t) is int and t >= 0, "bad checkpoint time")
    check(type(heading) is int and 0 <= heading < 4, "bad heading")
    check(len(set(coords)) == len(coords), "repeated black site")
    return set(coords), (pos, heading), t, x, y


def simulate(seed):
    black, pose, t, x, y = seed
    ink, letters = black.copy(), []
    for _ in range(t):
        pose, b = step(ink, pose)
        letters.append(b)
    if x is None and y is None:
        x = (-8-pose[0][0])//2
        y = (pose[0][1]-40)//2
    check(type(x) is int and type(y) is int and min(x, y) >= -8, "bad signed pair")
    check(pose == entrance(x, y), "checkpoint is not a northwest entrance")
    return ink, "".join(letters), x, y


class Walk:
    """From the least extended pair in one class to a finite checkpoint."""

    def __init__(self, calc, x, y):
        check(min(x, y) >= -8, "axis below -8")
        self.calc = calc
        self.start = base(x-y)
        self.end = x, y
        self.m = clock(x, y)-clock(*self.start)
        self.grow = max(0, -x, -y)
        self.regular = x+self.grow, y+self.grow
        self.laps, self.cuts, self.poses, letters = [], [], [], []
        a, b = self.start
        pose = entrance(a, b)
        for i in range(min(self.regular)+9):
            pair = a+i, b+i
            check(pose == entrance(*pair), "wrong lap start")
            self.laps.append(pair)
            self.cuts.append(len(letters))
            if pair != self.regular:
                for c in calc.word(*pair):
                    self.poses.append(pose)
                    letters.append(c)
                    pose = advance(pose, c)
        self.poses.append(pose)
        self.word = "".join(letters)
        self.full = expand(calc.grid, *self.regular)
        check(self.laps[-1] == self.regular, "unexpected terminal pair")
        check(self.poses[self.m] == entrance(x, y), "incorrect signed clock")
        check(self.at(self.m) == (x, y, 0), "incorrect signed boundary")

    def at(self, j):
        k = bisect.bisect_right(self.cuts, j)-1
        return (*self.laps[k], j-self.cuts[k])

    def verify(self, black):
        """Verify a physical candidate already at self.end."""
        pose, ink = entrance(*self.end), black.copy()
        for c in self.word[self.m:]:
            pose, actual = step(ink, pose)
            check(actual == c, "failure in remaining signed laps")
        check(pose == entrance(*self.regular), "bad regular endpoint")
        guard(ink ^ self.full, *self.regular, self.calc.footprint)

    def first(self, turns):
        t, j = len(turns), self.m
        while t and j and turns[t-1] == self.word[j-1]:
            t -= 1
            j -= 1
        return t, j

    def released(self):
        """Yield every admissible positive offset in descending order.

        The second item is a mutable demand board, valid until the next
        iteration. Copy it to retain a particular phase.
        """
        now, seen = self.full.copy(), set()
        for i in reversed(range(len(self.word))):
            q, b = self.poses[i][0], self.word[i]
            j = i+1
            if j <= self.m and q not in seen and not future(
                    q, *self.regular, self.calc.footprint):
                check(q not in now, "released site in demand")
                alt = "L" if b == "R" else "R"
                prior = undo(self.poses[j], alt)
                check(prior[0] == q, "predecessor position changed")
                row = dict(j=j, x=self.at(j)[0], y=self.at(j)[1], offset=self.at(j)[2],
                           prev_x=q[0], prev_y=q[1], reference=b, alternate=alt,
                           before_heading=prior[1], next_x=self.poses[j][0][0],
                           next_y=self.poses[j][0][1], next_heading=self.poses[j][1],
                           required=len(now), before_required=len(now)+(alt == "L"))
                yield row, now
            seen.add(q)
            if b == "L":
                check(q not in now, "L must leave white")
                now.add(q)
            else:
                now.discard(q)
        check(len(now) == 741+16*sum(self.start), "wrong entrance demand")

    def example(self, row, required):
        j, c = row["j"], row["alternate"]
        pose, ink = self.poses[j], required.copy()
        immediate = self.calc.check_join(ink, pose, self.word[j:], *self.regular)
        pose = undo(pose, c)
        if c == "L":
            ink.add(pose[0])
        check(len(ink) == row["before_required"], "wrong predecessor demand")
        previous = self.calc.check_join(ink, pose, c+self.word[j:], *self.regular)
        return immediate, previous


def describe(calc, seed=None, pair=None, select=None, out=None, table=None):
    if seed:
        black, turns, x, y = simulate(seed)
    else:
        x, y = pair
    walk = Walk(calc, x, y)
    print(f"checkpoint ({x},{y}), d={x-y}, representative {walk.start}, m={walk.m}")
    earliest = None
    if seed:
        walk.verify(black)
        t, j = walk.first(turns)
        print(f"{len(seed[0])} initial marks, checkpoint after {len(turns)} turns")
        print(f"earliest T={t}, j={j}, lap (x,y,offset)={walk.at(j)}, pose={walk.poses[j]}")
        if t and j:
            earliest = j
            print(f"previous site {walk.poses[j-1][0]}, "
                  f"actual {turns[t-1]}, canonical {walk.word[j-1]}")
        elif not t:
            print("The initial turn sequence already agrees.")
        else:
            print("The first agreed turn is at the beginning of the representative.")
    rows = []
    for row, required in walk.released():
        rows.append(row)
        if row["j"] == earliest:
            check(row["alternate"] == turns[t-1], "bad mismatch direction")
            print(f"verified release, immediate demand {row['required']}, "
                  f"one-turn demand {row['before_required']}")
        if select is not None and row["j"] == select:
            out.mkdir(parents=True, exist_ok=True)
            immediate, previous = walk.example(row, required)
            for tag, data in [("goal", immediate), ("opposite", previous)]:
                name = out / f"j{select}-{tag}.json"
                name.write_text(json.dumps(data)+"\n", encoding="utf-8")
                print(f"{name} has {len(data['black'])} black sites")
    indices = {row["j"] for row in rows}
    check(earliest is None or earliest in indices, "the last mismatch is not released")
    check(select is None or select in indices, "requested site has a future read or is out of range")
    print(f"{len(rows)} admissible last mismatches among {walk.m} positive offsets")
    if table:
        fields = ("j", "x", "y", "offset", "prev_x", "prev_y", "reference", "alternate",
                  "before_heading", "next_x", "next_y", "next_heading", "required", "before_required")
        with table.open("w", newline="", encoding="utf-8") as f:
            writer = csv.DictWriter(f, fieldnames=fields)
            writer.writeheader()
            writer.writerows(reversed(rows))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--board", type=Path, default=BOARD)
    source = ap.add_mutually_exclusive_group(required=True)
    source.add_argument("--seed", type=Path, help="rectangular JSON or search .in")
    source.add_argument("--pair", nargs=2, type=int, metavar=("X", "Y"),
                        help="directly enumerate offsets through this signed entrance")
    ap.add_argument("--table", type=Path, help="write admissible mismatch offsets as CSV")
    ap.add_argument("--select", type=int, help="choose a released offset j from that table")
    ap.add_argument("--examples", type=Path, help="where to write both verified examples")
    args = ap.parse_args()
    if (args.select is None) != (args.examples is None):
        ap.error("use --select and --examples together")
    with contextlib.redirect_stdout(io.StringIO()):
        calc = Examples(args.board, cover=True)
    describe(calc, load(args.seed) if args.seed else None, args.pair,
             args.select, args.examples, args.table)


if __name__ == "__main__":
    main()
