"""Construct and verify explicit rectangular spiral witnesses.

Use --x and --y to choose a lap by its signed axis parameters.
Add --examples DIR to save JSON files in the rectangular join format.
Use --cover to advance the checkpoint until all seed sites have been
read. All reported joins have nonnegative parameters.
"""
import argparse
import json
from pathlib import Path

from startup import (BOARD, LANE, advance, check, clock, forward,
                     partner, step, undo)


def entrance(x, y):
    return ((-8 - 2*x, 40 + 2*y), 0)


def spread(a, n):
    check(n >= 0, "negative inverse iteration")
    if a < -2:
        return (a - 2*n,)
    if a > 1:
        return (a + 2*n,)
    return range(a - 2*n, a + 2*n + 1, 4)


def expand(cells, x, y):
    return {(u, v) for a, b in cells for u in spread(a, x) for v in spread(b, y)}


def pull(a, n):
    # Outside the central strip the motion is linear. Inside it has period two.
    if a < -2:
        j = min(n, (-a-1)//2)
        a, n = a + 2*j, n-j
    if a > 1:
        j = min(n, a//2)
        a, n = a - 2*j, n-j
    if n % 2:
        return a+2 if a < 0 else a-2
    return a


def guard(diff, x, y, footprint):
    seen = set()
    for a, b in diff:
        z = pull(a, x), pull(b, y)
        while z not in seen:
            check(z not in footprint, "a discrepancy can affect a future turn")
            seen.add(z)
            z = partner(z)
    return seen


def demand(end, trace):
    live = end.copy()
    for pose, turn in reversed(trace):
        if turn == "R":
            live.discard(pose[0])
        else:
            check(pose[0] not in live, "a prescribed L must leave a white site")
            live.add(pose[0])
    return live


class Examples:
    def __init__(self, board, cover=False):
        self.cover = cover
        trace, self.footprint, _, masks = forward(board)
        self.grid = masks[0]
        turns = "".join(c for _, c in trace[:clock(1)])
        self.b, self.a = turns[:303], turns[1837:2200]
        self.min89 = demand(masks[1], trace[89:clock(1)])
        check(len(self.min89) == 731, "wrong base phase minimum")
        check(turns == self.word(0, 0), "wrong reference word")

    def word(self, x, y):
        check(min(x, y) >= -9, "a negative connector count has no meaning")
        return (self.b + LANE*(11+y) + self.b + LANE*(9+x)
                + self.b + LANE*(9+y) + self.a + LANE*(9+x))

    def check_join(self, black, pose, prefix, x, y):
        state, now, unread = pose, black.copy(), black.copy()
        steps = 0
        for iteration in range(8):
            if iteration:
                prefix = self.word(x, y)
                x, y = x+1, y+1
            for turn in prefix:
                unread.discard(state[0])
                state, actual = step(now, state)
                check(actual == turn, f"mismatched turn at offset {steps}")
                steps += 1
            if not self.cover or not unread:
                break
        check(not self.cover or not unread, "unread initial black cell")
        check(state == entrance(x, y), "wrong final pose")
        target = expand(self.grid, x, y)
        check(len(target) == 741 + 16*(x+y), "wrong target size")
        guard(now ^ target, x, y, self.footprint)
        return dict(pos=pose[0], heading=pose[1], steps=steps,
                    x=x, y=y, black=sorted(black))

    def prefix(self, x, y):
        """At least one lap, ending at nonnegative parameters."""
        check(min(x, y) >= -8, "a connector slot is empty")
        count = max(1, -x, -y)
        word = "".join(self.word(x+i, y+i) for i in range(count))
        state, trace = entrance(x, y), []
        for turn in word:
            trace.append((state, turn))
            state = advance(state, turn)
        check(state == entrance(x+count, y+count), "wrong prefix endpoint")
        return word, trace, x+count, y+count

    def signed(self, x, y):
        """Prepend the laps needed to reach nonnegative parameters."""
        if min(x, y) >= 0:
            return self.check_join(expand(self.grid, x, y), entrance(x, y), "", x, y)
        word, trace, u, v = self.prefix(x, y)
        live = demand(expand(self.grid, u, v), trace)
        check(len(live) == 741 + 16*(x+y), "unexpected signed entrance demand")
        return self.check_join(live, entrance(x, y), word, u, v)

    def startup(self, x, y, offset, preliminary):
        check((offset, preliminary) in {(89, ""), (89, "RR"), (0, "R")},
              "unknown equality case")
        word, trace, u, v = self.prefix(x, y)
        pose = trace[offset][0]
        live = demand(expand(self.grid, u, v), trace[offset:])
        if min(x, y) >= 0:
            base = self.min89 if offset else self.grid
            check(live == expand(base, x, y), "wrong projected demand")
        for turn in reversed(preliminary):
            pose = undo(pose, turn)
            live.discard(pose[0])
        value = 1462 if offset else 1481
        check(2*len(live) + len(preliminary) == value+32*(x+y), "wrong equality cost")
        return self.check_join(live, pose, preliminary + word[offset:], u, v)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--x", type=int, default=1)
    ap.add_argument("--y", type=int, default=2)
    ap.add_argument("--board", type=Path, default=BOARD)
    ap.add_argument("--examples", type=Path)
    ap.add_argument("--cover", action="store_true")
    args = ap.parse_args()
    x, y = args.x, args.y
    check(min(x, y) >= -8, "an axis below -8 gives an empty connector slot")
    calc = Examples(args.board, args.cover)
    seeds = {"entrance": calc.signed(x, y)}
    for name, phase, turns in (("start-r", 0, "R"), ("phase89", 89, ""),
                               ("phase89-rr", 89, "RR")):
        seeds[name] = calc.startup(x, y, phase, turns)
    for name, data in seeds.items():
        print(name, len(data["black"]), "black cells, verified join after",
              data["steps"], "turns at levels", data["x"], data["y"])
        if args.examples:
            args.examples.mkdir(parents=True, exist_ok=True)
            file = args.examples / f"rect-{x}-{y}-{name}.json"
            file.write_text(json.dumps(data) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
