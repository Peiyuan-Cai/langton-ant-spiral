"""Replay the fourth vertical compression and its local edits."""
import argparse
import hashlib
import json
import subprocess
from pathlib import Path

from replay import check, combine, read_goal, read_seed, rows, step, trace
from target import write_goal

HERE = Path(__file__).resolve().parent
CASES = (
    ("fourth_east", (0, 1, -2, 8, 620, 23, 12, 2, 230000, 0, 0, 0, 0, 0, 0, 1)),
    ("fourth_west", (0, -1, 1, 8, 240, 21, 43, 2, 510000, 18, 2,
                     4158, 4388, 2748, 3268, 0, 3500, 39, 2, 200000, 1148, 1958,
                     850, 1138, "--allow-free")),
)
DIGEST = "e8bade225ae9d8ea0892a07495caef97543383b81680e4eaec56da1cb9e3de51"


def crossings(poses):
    """Preserve both the direction and location of each crossing of x = −1.5."""
    return [(a, b) for a, b in zip(poses, poses[1:]) if (a[0] < -1) != (b[0] < -1)]


def change_donor(work):
    source = work / "third127.in"
    target = work / "-2_-3.goal"
    old = trace(source, target)
    t, start, initial = read_seed(source)
    initial ^= {(-9, 17), (-9, 19), (-9, 20), (-6, 20)}
    check(len(initial) == 129, "Unexpected donor size")
    output = work / "west129.in"
    with output.open("w") as f:
        print(t, *start, len(initial), file=f)
        for p in sorted(initial, key=lambda p: (p[1], p[0])):
            print(*p, file=f)
    new = trace(output, target)
    check(crossings(old) == crossings(new), "The donor change moved a boundary event")
    print(f"{output}  129 marks, {len(crossings(old))} crossing poses retained")
    return output


def reduce(work, donor, goal):
    _, _, initial = read_seed(donor)
    target, required = read_goal(goal)
    final, mask = read_goal(work / "2_0.goal")
    history = rows(HERE / "fourth_reductions.txt")
    check(len(history) == 49, "Wrong edit count")
    for i, (t, x, y, d, cost, k, *values) in enumerate(history, 1):
        changes = set(zip(values[::2], values[1::2]))
        check(len(changes) == k and len(values) == 2 * k, f"Bad edit {i}")
        initial ^= changes
        check(0 < t < 200000 and len(initial) == cost and d in range(4), f"Bad header {i}")
        pose, board = (x, y, d), set(initial)
        unseen, last_read = set(initial), 0
        for j in range(t):
            if pose[:2] in unseen:
                unseen.remove(pose[:2])
                last_read = j + 1
            pose = step(pose, board)
        check(pose == target, f"Pose mismatch at {i}")
        check(all((p in board) == bit for p, bit in required.items()), f"Color mismatch at {i}")
    check(not unseen and last_read == 9390, "Unexpected first-read times")
    check((t, x, y, d, cost) == (14221, 18, -3, 1, 126), "Wrong final seed")
    for _ in range(9184):
        pose = step(pose, board)
    check(pose == final and all((p in board) == bit for p, bit in mask.items()),
          "Four-lap comparison failed")
    payload = {"black": sorted(initial), "pos": (x, y), "dir": "NESW"[d]}
    digest = hashlib.sha256(json.dumps(payload, sort_keys=True, separators=(",", ":")).encode())
    check(digest.hexdigest() == DIGEST, "Seed digest mismatch")
    ordered = sorted(initial, key=lambda p: (p[1], p[0]))
    with (work / "fourth126.in").open("w") as f:
        print(t, x, y, d, cost, file=f)
        for p in ordered:
            print(*p, file=f)
    data = dict(pos=[x, y], heading=d, steps=t + 9184, x=2, y=0, black=sorted(initial))
    path = work / "fourth126.json"
    path.write_text(json.dumps(data, separators=(",", ":")) + "\n")
    print(f"{path}  {cost} marks, all read by step {last_read}, "
          f"signed comparison {t}, rectangular comparison {t + 9184}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("work", type=Path, help="Output directory of third.py")
    parser.add_argument("--search", type=Path, help="Compiled search executable")
    args = parser.parse_args()
    work = args.work.resolve()
    check(work != HERE / "examples", "Use a separate work directory")
    donor = change_donor(work)
    goal = work / "-2_-4.goal"
    write_goal(args.reference, goal, -2, -4)
    write_goal(args.reference, work / "2_0.goal", 2, 0)
    examples = HERE / "examples"
    if args.search:
        for name, params in CASES:
            subprocess.run([args.search.resolve(), goal, donor, work / name,
                            *map(str, params)], check=True)
            for ext in (".half", ".plan"):
                check((work / name).with_suffix(ext).read_bytes() ==
                      (examples / name).with_suffix(ext).read_bytes(),
                      "Search output differs from stored witness")
        examples = work
    result = work / "fourth173.in"
    combine(goal, donor, examples / "fourth_east", examples / "fourth_west", result)
    reduce(work, result, goal)


if __name__ == "__main__":
    main()
