"""Replay the published 156 to 155 reduction by a complete window scan.

The five changes fit in a 9 by 4 rectangle. Only that rectangle is mutable.
The check allows arbitrary trajectories up to the old comparison time.
"""

from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify import ROOT, Board, STEP, check, close, load_seed, project, require, target


def main():
    records = ROOT / "records"
    seed, limit, k = load_seed(records / "156/seed.json")
    expected, delay, lap = load_seed(records / "155/seed.json")
    require(k == lap == 1, "Comparison lap changed")
    check(seed, limit, 1)
    goal, _, footprint = target(1)
    window = [(x, y) for y in range(-15, -11) for x in range(17, 26)]
    base = seed.black.difference(window)
    if len(seed.black) - len(base) != 3:
        raise ValueError("This window should contain three marks")
    probes = hits = 0
    for count in range(3):
        for marks in combinations(window, count):
            probes += 1
            initial = base.union(marks)
            board = set(initial)
            x, y = seed.pos
            d = seed.heading
            for t in range(limit + 1):
                if (x, y) == goal.pos and d == goal.heading:
                    changed = board ^ goal.black
                    if close({project(q, 1) for q in changed}).isdisjoint(footprint):
                        trial = Board(initial, seed.pos, seed.heading)
                        result, _ = check(trial, t, 1)
                        print(
                            probes,
                            "marks",
                            marks,
                            "time",
                            t,
                            "count",
                            result["count"],
                            "digest",
                            trial.digest(),
                            flush=True,
                        )
                        require(
                            (trial, t) == (expected, delay),
                            "Unexpected successful layout",
                        )
                        hits += 1
                        break
                if t == limit:
                    break
                p = x, y
                if p in board:
                    board.remove(p)
                    d = (d - 1) % 4
                else:
                    board.add(p)
                    d = (d + 1) % 4
                dx, dy = STEP[d]
                x += dx
                y += dy
    require(probes == 667 and hits == 1, "The window result changed")
    print("Tested", probes, "layouts and found", hits, "successful layouts")


if __name__ == "__main__":
    main()
