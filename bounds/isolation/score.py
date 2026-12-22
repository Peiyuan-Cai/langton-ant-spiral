"""Sharp weighted startup cost for any turn suffix of the original spiral.

Only the first lap needs a finite search. See README.md for the argument
covering arbitrary delays, phases, later laps and unbounded board positions.
"""

import sys
from collections import Counter
from functools import lru_cache
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from startup import BOARD, STEP, check, check_example, clock, forward, undo

LIMIT = 8348
LOSS = 40


@lru_cache(None)
def near(p):
    return tuple((p[0] + x, p[1] + y) for x, y in STEP)


def islands(black):
    return {p for p in black if black.isdisjoint(near(p))}


def lower(needed):
    """For every superset of needed, including marks outside the footprint."""
    alone = islands(needed)
    around = Counter(q for p in alone for q in near(p))
    loss = sum(4 * k - 11 for k in around.values() if k >= 3)
    return 11 * len(needed) + 4 * len(alone) - loss


def branch(pose, needed, depth, visits):
    visits[depth] += 1
    if 11 * len(needed) + 5 * depth >= LIMIT + LOSS:
        return
    bound = lower(needed) + 5 * depth
    check(bound >= LIMIT, "An endpoint is too cheap for this argument")
    if bound >= LIMIT + LOSS:
        return
    check(depth < 40, "Unresolved predecessor tree")
    right = undo(pose, "R")
    q = right[0]
    # Allow either color when q has no required mark, even if other
    # information about its later reads might exclude a branch.
    branch(right, needed - {q}, depth + 1, visits)
    if q not in needed:
        branch(undo(pose, "L"), needed | {q}, depth + 1, visits)


def sweep(trace, footprint, end, terminal):
    needed = terminal.copy()
    visits = Counter()
    best = 10**9
    phases = []
    for t in reversed(range(clock(1))):
        pose, c = trace[t]
        q = pose[0]
        if c == "L":
            needed.add(q)
        else:
            needed.discard(q)
        if t == 89:
            witness = needed - {(-16, 39)}
            check((len(witness), len(islands(witness))) == (730, 77), "Witness counts")
            check(
                11 * len(witness) + 4 * len(islands(witness)) + 5 * 2 == LIMIT,
                "Witness score",
            )
            check_example(witness, ((-16, 39), 1), "RR", trace, footprint, end)
        if 11 * len(needed) >= LIMIT + LOSS:
            continue
        root = lower(needed)
        best = min(root, best)
        if root < LIMIT + LOSS:
            phases.append(t)
            branch(pose, needed, 0, visits)
    check(len(needed) == 741, "Unexpected demand at time zero")
    check(best == 8349, "Unexpected phase minimum")
    print(f"Minimum immediate lower estimate {best}.")
    print(
        f"Explored {len(phases)} phases, {sum(visits.values())} nodes, depth {max(visits)}."
    )
    print(f"First lap checked. Score {LIMIT} attained at phase 89 with I=77.")


if __name__ == "__main__":
    trace, first, end, masks = forward(BOARD)
    sweep(trace, first, end, masks[1])
