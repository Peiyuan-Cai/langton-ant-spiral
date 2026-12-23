"""Verify the finite checks behind the sharp startup inequality 2N + T >= 1462.

Run from any directory with Python 3.10+. No packages are required.
The infinite argument and its precise scope are in SHARP.md.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

BOARD = Path(__file__).resolve().parents[1] / "sources/gundersen741.txt"
BOARD_HASH = "8053e8e55dda5f9c6781414412221ec6cb0046895592ff77f201f7e72bddaa28"
START = ((-8, 40), 0)
STEP = ((0, 1), (1, 0), (0, -1), (-1, 0))
FORBIDDEN = ("RRRRR", "LRRRL", "RLRRRRLRRRRLR")
LANE = "RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def advance(pose, turn):
    (x, y), d = pose
    d = (d + (1 if turn == "R" else -1)) % 4
    dx, dy = STEP[d]
    return ((x + dx, y + dy), d)


def undo(pose, turn):
    (x, y), d = pose
    dx, dy = STEP[d]
    return ((x - dx, y - dy), (d + (-1 if turn == "R" else 1)) % 4)


def step(black, pose):
    turn = "L" if pose[0] in black else "R"
    black.symmetric_difference_update({pose[0]})
    return advance(pose, turn), turn


def check_growth():
    # At the starting site, the two readings would have to be equal.
    for bad in FORBIDDEN:
        for heading in range(4):
            pose = ((0, 0), heading)
            start_reads = ""
            for turn in bad:
                if pose[0] == (0, 0):
                    start_reads += turn
                pose = advance(pose, turn)
            check(start_reads in ("LL", "RR"), "Missing forbidden-word contradiction")

    states = sorted({w[:k] for w in FORBIDDEN for k in range(len(w))},
                    key=lambda s: (len(s), s))
    edges = []
    for u in states:
        for turn in ("R", "L"):
            word = u + turn
            if word.endswith(FORBIDDEN):
                continue
            v = max((x for x in states if word.endswith(x)), key=len)
            edges.append((u, v, 1 if turn == "R" else -3))

    # Compute and then independently verify the inequalities on the potential.
    cap = {"": 0}
    for _ in range(len(states)):
        for u, v, weight in edges:
            if u in cap and (v not in cap or cap[v] < cap[u] + weight):
                cap[v] = cap[u] + weight
    check(len(states) == len(cap) == 20, "Wrong state count")
    check(cap[""] == 0 and max(cap.values()) == 6, "Wrong potential range")
    check(all(cap[u] + weight <= cap[v] for u, v, weight in edges),
          "Invalid potential certificate")
    pose = ((0, 0), 0)
    white_start = set()
    for turn in "RRRRLRRRRLRRRR":
        pose, actual = step(white_start, pose)
        check(turn == actual, "Wrong all-white prefix")
    check(len(white_start) == 10, "Growth equality case failed")
    print("Growth bound: 20 states, 40 checked cases, max potential 6")
    print("The initially white board attains equality in 14 moves.")


def partner(z):
    return tuple(v + 2 if v < 0 else v - 2 for v in z)


def enlarge(cells):
    return {(x, y) for a, b in cells for x in (a - 2, a + 2)
            for y in (b - 2, b + 2) if partner((x, y)) == (a, b)}


def clock(k):
    return 64 * k * k + 2424 * k


def lap_word(k, b, a):
    return (b + LANE * (k + 11) + b + LANE * (k + 9)
            + b + LANE * (k + 9) + a + LANE * (k + 9))


def check_blocks(b, a):
    for word, target in ((b, 31), (a, 39), (LANE, 0)):
        net = peak = 0
        for char in reversed(word):
            net += 1 if char == "R" else -1
            peak = max(peak, net)
        check((net, peak) == (target, target + 1), "Block gain or suffix bound")
    print("Block checks: B +31, A +39, V +0. Maximum lap suffix gain 133.")


def forward(board):
    text = board.read_text(encoding="ascii")
    check(sha256(text.encode()).hexdigest() == BOARD_HASH, "Wrong reference grid")
    start = {(j - 38, 46 - i) for i, row in enumerate(text.splitlines())
             for j, c in enumerate(row) if c == "X"}
    check(len(start) == 741, "Wrong reference count")
    pose, black, trace = START, start.copy(), []
    for k in range(3):
        for _ in range(clock(k), clock(k + 1)):
            before = pose
            pose, turn = step(black, pose)
            trace.append((before, turn))
        turns = "".join(turn for _, turn in trace[clock(k):])
        if k == 0:
            footprint = {p[0] for p, _ in trace}
            end0 = black.copy()
            b, a = turns[:303], turns[1837:2200]
            check_blocks(b, a)
        check(turns == lap_word(k, b, a), f"Wrong lap word at lap {k}")

    hist = Counter()
    for z in start:
        q = z
        for k in range(7):
            if q in footprint:
                hist[k] += 1
                break
            q = partner(q)
        else:
            raise ValueError(f"Missing read witness for {z}")
    check([hist[k] for k in range(7)] == [545, 64, 48, 40, 28, 12, 4],
          "Unexpected first-hit distribution")
    masks = [start]
    for _ in range(4):
        masks.append(enlarge(masks[-1]))
    check(list(map(len, masks)) == [741, 773, 805, 837, 869], "Wrong enlarged sizes")
    check(masks[3] <= black, "Required set missing at lap 3")
    print("Initial black cells by first lap of use:", [hist[k] for k in range(7)])
    print("Lap-start live witnesses, laps 0 to 4:", list(map(len, masks)))
    return trace, footprint, end0, masks


def explore(pose, required, depth, counts):
    """All earlier histories must follow at least one branch.

    Unknown sites include possible compulsory white sites. Permitting both
    predecessor colors at such a site can only make certification harder.
    """
    counts[depth] += 1
    cost = 2 * len(required) + depth
    if cost >= 1468:
        return
    check(cost >= 1462, "A reverse node violates the proposed bound")
    check(depth < 16, "Depth limit exhausted before the bound was proved")
    right = undo(pose, "R")
    q = right[0]
    explore(right, required - {q}, depth + 1, counts)
    if q not in required:
        explore(undo(pose, "L"), required | {q}, depth + 1, counts)


def sweep(trace, masks):
    required = masks[3].copy()
    counts = Counter()
    minima = []
    low_phases = 0
    for k in reversed(range(3)):
        profile = []
        for t in reversed(range(clock(k), clock(k + 1))):
            pose, turn = trace[t]
            if turn == "L":
                required.add(pose[0])
            else:
                required.discard(pose[0])
            profile.append((len(required), t - clock(k)))
            if len(required) < 734:
                low_phases += 1
                explore(pose, required, 0, counts)
            if t == 89:
                example = required.copy()
        check(required == masks[k], f"Unexpected backward mask at lap {k}")
        minimum = min(n for n, _ in profile)
        offsets = sorted(t for n, t in profile if n == minimum)
        check((minimum, offsets) == (731 + 32*k, [89, 108]), "Wrong minimum")
        minima.append(minimum)
    print("First three lap minima:", minima[::-1])
    print(f"Explored {low_phases} phases, {sum(counts.values())} nodes, "
          f"maximum depth {max(counts)}")
    return example


def check_example(black, pose, preliminary, trace, footprint, end0):
    # Simulate the example to the start of lap 1. Check its guard there.
    now = black.copy()
    for expected in preliminary:
        pose, actual = step(now, pose)
        check(expected == actual, "Wrong preliminary turn")
    for expected_pose, expected in trace[89:clock(1)]:
        check(pose == expected_pose, "Suffix pose mismatch")
        pose, actual = step(now, pose)
        check(expected == actual, "Suffix turn mismatch")
    check(pose == ((-10, 42), 0), "Wrong lap-1 pose")
    guard = set()
    for z in now ^ end0:
        y = partner(z)
        while y not in guard:
            check(y not in footprint, "A discrepancy may be read in a later lap")
            guard.add(y)
            y = partner(y)
    print(f"Equality case: N={len(black)}, T={len(preliminary)}, phase 89")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--board", type=Path, default=BOARD, help="path to gundersen741.txt")
    ap.add_argument("--examples", type=Path, help="optional directory for two witness JSON files")
    args = ap.parse_args()
    check_growth()
    trace, footprint, end0, masks = forward(args.board)
    required = sweep(trace, masks)
    pose = trace[89][0]
    for turns in ("", "RR"):
        if turns:
            for turn in reversed(turns):
                pose = undo(pose, turn)
                required.discard(pose[0])
        check(2 * len(required) + len(turns) == 1462, "Wrong equality case")
        check_example(required, pose, turns, trace, footprint, end0)
        if args.examples:
            args.examples.mkdir(exist_ok=True, parents=True)
            path = args.examples / f"suffix-{len(required)}.json"
            payload = dict(black=sorted(required), pos=pose[0], heading=pose[1],
                           k=1, steps=len(turns) + clock(1) - 89)
            path.write_text(json.dumps(payload) + "\n", encoding="utf-8")
    print("All finite checks passed. See SHARP.md for the infinite argument.")


if __name__ == "__main__":
    main()
