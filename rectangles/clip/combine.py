#!/usr/bin/env python3
"""Rebuild two donors, combine their edit masks and check every improvement."""

import argparse
from itertools import combinations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
END = (-10, 40, 0)
DELTA = ((0, 1), (1, 0), (0, -1), (-1, 0))


def require(test, message):
    if not test:
        raise ValueError(message)


def step(board, pose):
    x, y, d = pose
    p = x, y
    d = (d + (3 if p in board else 1)) % 4
    board.symmetric_difference_update((p,))
    dx, dy = DELTA[d]
    return x + dx, y + dy, d


def f(x):
    return x + (2 if x < 0 else -2)


def reference(path):
    rows = path.read_text().splitlines()
    require(len(rows) == 86 and all(len(r) == 78 for r in rows), "bad dimensions")
    require(set("".join(rows)) <= {".", "X"}, "invalid reference character")
    seed = {
        (j - 38, 46 - i)
        for i, row in enumerate(rows)
        for j, c in enumerate(row)
        if c == "X"
    }
    require(len(seed) == 741, "bad reference population")
    board = seed.copy()
    pose = (-8, 40, 0)
    first = set()
    for _ in range(2488):
        first.add(pose[:2])
        pose = step(board, pose)
    require(pose == (-10, 42, 0), "wrong end of first reference lap")
    # The rectangular target has one additional horizontal expansion.
    # For each X, all inverse images under f are among X-2 and X+2.
    target = {(x, y) for X, y in seed for x in (X - 2, X + 2) if f(x) == X}
    return target, first


def closure(board, target, first):
    diff = board ^ target
    pending = {(f(x), y) for x, y in diff}
    projected = len(pending)
    seen = set()
    while pending:
        seen.update(pending)
        pending = {(f(x), f(y)) for x, y in pending} - seen
    return {
        "end_black": len(board),
        "differences": len(diff),
        "projected": projected,
        "closure": len(seen),
        "hits": len(seen & first),
    }


def replay(initial, start, ref, lower, upper):
    board = initial.copy()
    pose = start
    unread = initial.copy()
    latest = 0
    for t in range(upper + 1):
        if t >= lower and pose == END:
            data = closure(board, *ref)
            if data["hits"] == 0:
                return dict(
                    count=len(initial),
                    steps=t,
                    unread=len(unread),
                    all_read_by=latest,
                    **data,
                )
        if t == upper:
            break
        if pose[:2] in unread:
            unread.remove(pose[:2])
            latest = t + 1
        pose = step(board, pose)
    return None


def write_board(out, name, initial, pose, report):
    cells = sorted(initial, key=lambda p: (p[1], p[0]))
    data = dict(
        black=cells, pos=pose[:2], heading=pose[2], steps=report["steps"], kx=1, ky=0
    )
    (out / (name + ".json")).write_text(json.dumps(data, separators=(",", ":")) + "\n")
    with (out / (name + ".in")).open("w") as text:
        print(report["steps"], *pose, len(cells), file=text)
        for x, y in cells:
            print(x, y, file=text)


def cost(base, mask):
    return sum(-1 if p in base else 1 for p in mask)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("reference", type=Path, help="Gundersen 741-cell reference text")
    ap.add_argument("out", type=Path, help="output directory for the rebuilt boards")
    ap.add_argument(
        "--extra", type=int, default=4500, help="extra comparison time to search"
    )
    args = ap.parse_args()
    require(args.extra >= 0, "negative time allowance")
    args.out.mkdir(parents=True, exist_ok=True)
    ref = reference(args.reference)
    lines = (HERE / "w146.in").read_text().splitlines()
    delay, x, y, d, count = map(int, lines[0].split())
    base = {tuple(map(int, line.split())) for line in lines[1:]}
    require(len(base) == count == len(lines) - 1, "bad baseline count")
    start = x, y, d
    report = replay(base, start, ref, delay, delay)
    require(report and not report["unread"], "invalid baseline")
    results = {"baseline": report}
    masks = {}
    for name, donor in json.loads((HERE / "masks.json").read_text()).items():
        mask = set(map(tuple, donor["xor"]))
        require(len(mask) == len(donor["xor"]), "duplicate mask entries")
        old = base ^ mask
        t = donor["steps"]
        status = replay(old, start, ref, t, t)
        require(status and not status["unread"], "invalid donor " + name)
        masks[name] = mask
        results[name] = status
        write_board(args.out, name, old, start, status)

    hits = 0
    for (a, A), (b, B) in combinations(masks.items(), 2):
        common = A & B
        print(
            f"{a} and {b} overlap at {sorted(common)} with cost {cost(base, common):+d}"
        )
        for op, change in (
            ("xor", A ^ B),
            ("union", A | B),
            ("intersection", common),
            ("left_only", A - B),
            ("right_only", B - A),
        ):
            name = f"{a}_{b}_{op}"
            new = base ^ change
            if len(new) >= len(base):
                continue
            status = replay(new, start, ref, 0, delay + args.extra)
            if status is None:
                print(f"No certified join for {op} by step {delay + args.extra}")
                continue
            require(not status["unread"], "successful board has unread marks")
            write_board(args.out, name, new, start, status)
            results[name] = status
            hits += 1
    print(json.dumps(results, indent=2))
    (args.out / "report.json").write_text(json.dumps(results, indent=2) + "\n")
    require(hits, "no verified improvement within the time allowance")


if __name__ == "__main__":
    main()
