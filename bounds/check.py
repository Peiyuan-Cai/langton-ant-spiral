"""Finite checks for the exact suffix bound in DIRECT.md. Standard library only.

Coordinates as in Gundersen's paper. At time t the ant has made t moves and
has NOT read the square for move t. A dot is white and X is black.
"""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path

BOARD_HASH = "8053e8e55dda5f9c6781414412221ec6cb0046895592ff77f201f7e72bddaa28"
NORTH, EAST, SOUTH, WEST = range(4)
STEP = ((0, 1), (1, 0), (0, -1), (-1, 0))
INITIAL = ((-8, 40), NORTH)
CORNERS = ("NW", "SW", "SE", "NE")
LENGTHS = (303, 303, 303, 363)
REPETITIONS = (11, 9, 9, 9)
SIGNS = ((-1, 1), (-1, -1), (1, -1), (1, 1))
V = "RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"


def verify(condition, message):
    if not condition:
        raise ValueError(message)


def read_grid(path):
    raw = path.read_text(encoding="ascii")
    verify(sha256(raw.encode("ascii")).hexdigest() == BOARD_HASH,
           "Expected the unmodified Appendix A board from the pinned upstream")
    return {(j - 38, 46 - i) for i, row in enumerate(raw.splitlines())
            for j, c in enumerate(row) if c == "X"}


def lap_start(k):
    return 64 * k * k + 2424 * k


def partner(z):
    x, y = z
    return (x + 2 if x < 0 else x - 2, y + 2 if y < 0 else y - 2)


def inverse(v):
    return [u for u in (v - 2, v + 2) if (u + 2 if u < 0 else u - 2) == v]


def enlarge(board):
    return {(x, y) for a, b in board for x in inverse(a) for y in inverse(b)}


def quadrant(z):
    x, y = z
    return SIGNS.index((-1 if x < 0 else 1, -1 if y < 0 else 1))


def step(black, pose):
    """Mutate the board and return (new pose, turn at the old pose)."""
    (x, y), h = pose
    left = (x, y) in black
    h = (h + (-1 if left else 1)) % 4
    black.symmetric_difference_update({(x, y)})
    dx, dy = STEP[h]
    return ((x + dx, y + dy), h), ("L" if left else "R")


def compute_lap_zero(start):
    black = start.copy()
    pose = INITIAL
    occurrences = defaultdict(list)
    turns = []
    for q, (size, n) in enumerate(zip(LENGTHS, REPETITIONS)):
        for j in range(size + 32 * n):
            occurrences[pose[0]].append((q, j))
            pose, turn = step(black, pose)
            turns.append(turn)
    b, a = "".join(turns[:303]), "".join(turns[-363 - 9 * 32:-9 * 32])
    verify("".join(turns) == "".join(
        (b if q < 3 else a) + V * n for q, n in enumerate(REPETITIONS)),
        "lap 0 block decomposition")
    verify((len(turns), pose, len(black), len(occurrences)) ==
           (2488, ((-10, 42), NORTH), 873, 1277), "lap 0 statistics")
    bigger = enlarge(start)
    verify(len(bigger) == 773 and bigger < black, "enlargement")
    return b, a, occurrences, black - bigger


def check_initial(start, footprint):
    first = Counter()
    for z in start:
        p = z
        for k in range(7):
            if p in footprint:
                first[k] += 1
                break
            p = partner(p)
        else:
            raise ValueError(f"Initial cell {z} not reached by lap 6")
    verify([first[j] for j in range(7)] == [545, 64, 48, 40, 28, 12, 4],
           "first-hit distribution")
    counts = Counter((-2 <= x <= 1, -2 <= y <= 1) for x, y in start)
    verify(counts == {(False, False): 709, (False, True): 16, (True, False): 16},
           "central rows and columns")
    print("First hits by lap 0..6:", [first[j] for j in range(7)])
    print("Outside both strips, x only, y only, both:", 709, 16, 16, 0)


def check_last_visits(extra, occurrences):
    verify(len(extra) == 100, "number of extra cells")
    in_corner = [0] * 4
    in_previous = [0] * 4
    last = [set() for _ in range(4)]
    for z in extra:
        q = quadrant(z)
        verify(min(map(abs, z)) >= 6, f"{z} too close to central strips")
        visits = occurrences.get(z, [])
        verify(visits, f"{z} never read in lap 0")
        for i, j in visits:
            if i == q and j < LENGTHS[i]:
                in_corner[q] += 1
            else:
                end = LENGTHS[i] + 32 * REPETITIONS[i]
                verify(i + 1 == q and end - 32 <= j < end,
                       f"{z} at {(i, j)} outside corner or preceding last V")
                in_previous[q] += 1
        i, j = visits[-1]
        verify(i == q and j < LENGTHS[i], f"{z} last read at {(i, j)}")
        last[q].add(j)
    verify(in_corner == [33, 33, 33, 45] and in_previous == [0, 4, 4, 4],
           "counts of all visits to D")
    verify(list(map(len, last)) == [23, 23, 23, 31], "counts of last visits")
    print("Visits to D inside each corner:", in_corner)
    print("Visits to D in preceding last connector:", in_previous)
    print("Last visits inside each corner:", list(map(len, last)))
    return last


def profile(word, deaths):
    """At index s, include visits at offsets 0 <= j < s."""
    out = [0]
    for j, turn in enumerate(word):
        out.append(out[-1] + (1 if turn == "R" else -1) - (j in deaths))
    return out


def check_profiles(b, a, last):
    for label, word, deaths in zip(CORNERS, (b, b, b, a), last):
        active = profile(word, deaths)
        offsets = [i for i, v in enumerate(active) if v == min(active)]
        total = profile(word, set())
        verify((min(active), offsets, max(active), active[-1]) == (-10, [89, 108], 13, 8),
               f"{label} active profile")
        verify((min(total), total[-1]) == (-1, 39 if label == "NE" else 31),
               f"{label} total profile")
        print(label, "active min/offsets/max/net:", min(active), offsets,
              max(active), active[-1])
    v = profile(V, set())
    verify((min(v), max(v), v[-1]) == (-1, 3, 0), "connector profile")
    print("V active min/max/net:", min(v), max(v), v[-1])


def audit(start, footprint, witness):
    """Independent finite trajectory cross-check and witness extraction.

    Backward scan, active at t is defined using visits t <= u < t_10 only.
    This suffices for a lower bound even without the precise last-visit proof.
    """
    black = start.copy()
    pose = INITIAL
    trace = []
    snapshots = {}
    for t in range(lap_start(10)):
        if t in (89, 108):
            snapshots[t] = (black.copy(), pose)
        z = pose[0]
        pose, turn = step(black, pose)
        trace.append((z, turn))
    active = set()
    inv_counts = [0] * lap_start(3)
    for t in reversed(range(len(trace))):
        z, turn = trace[t]
        if turn == "L":
            active.add(z)
        else:
            active.discard(z)
        if t == lap_start(3):
            verify(len(active) == 837, "backward scan at t_3")
        if t >= len(inv_counts):
            continue
        inv_counts[t] = len(active)
        if t not in snapshots:
            continue
        state, pose = snapshots[t]
        verify(active <= state and len(active) == 731, f"active at {t}")
        unwanted = state - active
        remainder = {p for p, _ in trace[t:lap_start(1)]}
        verify(unwanted.isdisjoint(remainder), "deleted cell read in rest of lap 0")
        for z in unwanted:
            orbit = set()
            p = partner(z)
            while p not in orbit:
                verify(p not in footprint, f"deleted cell {z} read in later lap")
                orbit.add(p)
                p = partner(p)
        print(f"t={t}: {len(state)} total - {len(unwanted)} never read =",
              len(active), "at", pose)
        if t == 89:
            verify((len(state), len(unwanted), pose) == (744, 13, ((-17, 38), WEST)),
                   "t = 89 convention")
            if witness is not None:
                witness.write_text(json.dumps(dict(black=sorted(active), pos=pose[0],
                                                   heading=pose[1], reference_time=t))
                                   + "\n", encoding="utf-8")
    for k in range(3):
        vals = inv_counts[lap_start(k):lap_start(k + 1)]
        offsets = [i for i, n in enumerate(vals) if n == min(vals)]
        verify((min(vals), offsets) == (731 + 32 * k, [89, 108]), "backward scan")
        print(f"Independent finite lower bound, lap {k}:", min(vals), "at", offsets)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("board", type=Path, help="path to gundersen741.txt")
    ap.add_argument("--witness", type=Path, help="write the 731-cell t=89 seed as JSON")
    args = ap.parse_args()
    start = read_grid(args.board)
    verify(len(start) == 741, "initial black count")
    b, a, occurrences, extra = compute_lap_zero(start)
    check_initial(start, set(occurrences))
    last = check_last_visits(extra, occurrences)
    check_profiles(b, a, last)
    audit(start, set(occurrences), args.witness)
    print("OK. All finite checks passed. See DIRECT.md for the infinite argument.")


if __name__ == "__main__":
    main()
