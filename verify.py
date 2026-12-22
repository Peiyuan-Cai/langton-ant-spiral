#!/usr/bin/env python3
"""Check a two-colour ant seed against Gundersen's expanding spiral.

All coordinates are exact integers in the reference frame. No simulation
cutoff is used to infer the infinite conclusion. See README.md for the
argument using the reference lap theorem and the visit-list identity.
"""
import argparse
from dataclasses import dataclass
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SOURCES = ROOT / "sources"
STEP = ((0, 1), (1, 0), (0, -1), (-1, 0))
Point = tuple[int, int]
HASH_741 = "8053e8e55dda5f9c6781414412221ec6cb0046895592ff77f201f7e72bddaa28"
HASH_233 = "fa6cba7c70f6ca633d3e9edeb5e0e3868caf0512f5ded4cdc471ee5d21027a72"


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def point(a):
    require(isinstance(a, (list, tuple)) and len(a) == 2
            and all(type(v) is int for v in a), f"Bad cell {a!r}")
    return tuple(a)


def read_json(text):
    def unique(items):
        result = dict(items)
        require(len(items) == len(result), "Duplicate JSON key")
        return result
    return json.loads(text, object_pairs_hook=unique)


def cells(rows):
    require(isinstance(rows, list), "Expected a list of cells")
    result = frozenset(map(point, rows))
    require(len(result) == len(rows), "Duplicate cell")
    return result


def natural(n):
    require(type(n) is int and n >= 0, f"Expected a natural number, got {n!r}")
    return n


@dataclass(frozen=True)
class Board:
    black: frozenset[Point]
    pos: Point
    heading: int

    @classmethod
    def parse(cls, data):
        h = natural(data["heading"])
        require(h < 4, "Bad heading")
        return cls(cells(data["black"]), point(data["pos"]), h)

    def digest(self):
        payload = {"black": sorted(self.black), "pos": self.pos, "dir": "NESW"[self.heading]}
        return sha256(json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()).hexdigest()

    def grid(self):
        """Muller's text convention, translated so the contents fit tightly."""
        xs, ys = zip(*self.black, self.pos)
        wt, ht = range(min(xs), max(xs)+1), range(max(ys), min(ys)-1, -1)
        rows = [f"{max(ys)-self.pos[1]} {self.pos[0]-min(xs)} {self.heading}"]
        rows += ["".join("X" if (x, y) in self.black else "." for x in wt) for y in ht]
        return "\n".join(rows) + "\n"


def pinned(name, digest):
    blob = (SOURCES / name).read_bytes()
    require(sha256(blob).hexdigest() == digest, f"Source hash mismatch in {name}")
    return blob.decode("ascii").splitlines()


def picture(rows, x0, y0):
    require(all(len(row) == len(rows[0]) and set(row) <= {"X", "."} for row in rows),
            "Malformed board")
    return frozenset((x0+j, y0-i) for i, row in enumerate(rows)
                     for j, c in enumerate(row) if c == "X")


def reference():
    board = Board(picture(pinned("gundersen741.txt", HASH_741), -38, 46), (-8, 40), 0)
    require(len(board.black) == 741, "Bad reference count")
    return board


def muller():
    header, *rows = pinned("muller233.txt", HASH_233)
    i, j, h = map(int, header.split())
    board = Board(picture(rows, -29, 36), (j-29, 36-i), h)
    require(len(board.black) == 233 and board.pos == (25, 7) and h == 0, "Bad source")
    return board


def run(start, steps):
    """State after steps, and the ordered read sites and pre-flip bits."""
    b, p, h = set(start.black), start.pos, start.heading
    sites, bits = [], bytearray()
    for _ in range(natural(steps)):
        sites.append(p)
        color = p in b
        bits.append(color)
        if color:
            b.remove(p)
        else:
            b.add(p)
        h = (h + (-1 if color else 1)) % 4
        dx, dy = STEP[h]
        p = p[0]+dx, p[1]+dy
    return Board(frozenset(b), p, h), sites, bits


def lap_start(k):
    natural(k)
    return 64*k*k + 2424*k


def partner(p):
    x, y = p
    return (x+2 if x < 0 else x-2, y+2 if y < 0 else y-2)


def project(p, k):
    for _ in range(k):
        p = partner(p)
    return p


def close(points):
    seen = set()
    for p in points:
        while p not in seen:
            seen.add(p)
            p = partner(p)
    return seen


@lru_cache(None)
def target(k):
    base = reference()
    end0, sites, _ = run(base, 2488)
    footprint = frozenset(sites)
    require(len(footprint) == 1277 and len(end0.black) == 873
            and end0.pos == (-10, 42) and end0.heading == 0, "Bad lap 0")
    goal, _, bits = run(base, lap_start(k))
    require(goal.pos == (-8-2*k, 40+2*k) and goal.heading == 0, "Bad lap origin")
    return goal, bits, footprint


def check(start, steps, k):
    goal, ref_bits, footprint = target(k)
    end, sites, bits = run(start, steps)
    require((end.pos, end.heading) == (goal.pos, goal.heading), "Pose does not match")
    diff = end.black ^ goal.black
    image = {project(p, k) for p in diff}
    guard = close(image)
    require(guard.isdisjoint(footprint), "A difference lies on a future read site")
    last = 0
    pending = set(start.black)
    for i, p in enumerate(sites, 1):
        if p in pending:
            pending.remove(p)
            last = i

    # Each matching preceding turn uniquely determines the preceding pose.
    # The reference is not eventually periodic, so another lag is impossible.
    a, b = steps, len(ref_bits)
    while a and b and bits[a-1] == ref_bits[b-1]:
        a, b = a-1, b-1
    result = dict(count=len(start.black), sha256=start.digest(), steps=steps,
                  k=k, reference_steps=lap_start(k), position=end.pos,
                  heading="NESW"[end.heading], end_black=len(end.black),
                  reference_black=len(goal.black), differences=len(diff),
                  projected=len(image), closure=len(guard), hits=0,
                  earliest_match=(a, b), unread_initial=len(pending),
                  all_read_by=None if pending else last)
    return result, end


def load_seed(path):
    data = read_json(path.read_text())
    return Board.parse(data), natural(data["steps"]), natural(data["k"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seed", type=Path, nargs="?", help="default: seed.json and board.txt")
    args = parser.parse_args()
    start, steps, k = load_seed(args.seed or ROOT / "seed.json")
    result, _ = check(start, steps, k)
    if args.seed is None:
        require((len(start.black), start.digest(), steps, k) == (
            173, "cafa88fc10afcc569a8cf367988bcc17a72d9476b0dc5071935f6ab9dfa52027", 26154, 3),
            "Default seed differs from the published 173-cell input")
        require(start.grid() == (ROOT / "board.txt").read_text(), "board.txt differs")
        require(not result["unread_initial"], "Some initial black cells were missed")
    print(json.dumps(result, indent=2))
    print("PASS: same pose and all differences outside the future footprint (Gundersen, Lemma 2).")


if __name__ == "__main__":
    main()
