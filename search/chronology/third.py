"""Replay the third vertical compression and its local edits."""
import argparse
import hashlib
import json
import subprocess
from pathlib import Path

from replay import check, combine, read_goal, read_seed, rows, step, trace
from target import write_goal

HERE = Path(__file__).resolve().parent
CASES = (
    ("third_east", (0, 1, -2, 8, 540, 22, 32, 2, 1900000, 14, 2, 5820, 6020,
                    3670, 4540, 0, 5300, 25, 1, 300000, 2150, 2980, 90, 650, "--allow-free")),
    ("third_west", (0, -1, 1, 8, 620, 23, 7, 2, 500000, 0, 0, 0, 0, 0, 0, 1)),
)
DIGEST = "63bc0a566abbd3a2bdd4f4b489a3e4bf2eef656eeee122757e82f98bf0ce82b5"


def reduce(work, donor, goal):
    _, _, initial = read_seed(donor)
    target, required = read_goal(goal)
    final, mask = read_goal(work / "1_0.goal")
    history = rows(HERE / "third_reductions.txt")
    check(len(history) == 45, "Wrong edit count")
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
    check(not unseen and last_read == 9994, "Unexpected first-read times")
    check((t, x, y, d, cost) == (15381, 18, -1, 1, 127), "Wrong final seed")
    for _ in range(6888):
        pose = step(pose, board)
    check(pose == final and all((p in board) == bit for p, bit in mask.items()),
          "Three-lap comparison failed")
    payload = {"black": sorted(initial), "pos": (x, y), "dir": "NESW"[d]}
    digest = hashlib.sha256(json.dumps(payload, sort_keys=True, separators=(",", ":")).encode())
    check(digest.hexdigest() == DIGEST, "Seed digest mismatch")
    ordered = sorted(initial, key=lambda p: (p[1], p[0]))
    with (work / "third127.in").open("w") as f:
        print(t, x, y, d, cost, file=f)
        for p in ordered:
            print(*p, file=f)
    data = dict(pos=[x, y], heading=d, steps=t + 6888, x=1, y=0, black=sorted(initial))
    path = work / "third127.json"
    path.write_text(json.dumps(data, separators=(",", ":")) + "\n")
    print(f"{path}  {cost} marks, all read by step {last_read}, "
          f"signed comparison {t}, rectangular comparison {t + 6888}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("work", type=Path, help="Output directory of square.py")
    parser.add_argument("--search", type=Path, help="Compiled search executable")
    args = parser.parse_args()
    work = args.work.resolve()
    check(work != HERE / "examples", "Use a separate work directory")
    donor = work / "square133.in"
    trace(donor, work / "-2_-2.goal")
    goal = work / "-2_-3.goal"
    write_goal(args.reference, goal, -2, -3)
    write_goal(args.reference, work / "1_0.goal", 1, 0)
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
    result = work / "third172.in"
    combine(goal, donor, examples / "third_east", examples / "third_west", result)
    reduce(work, result, goal)


if __name__ == "__main__":
    main()
