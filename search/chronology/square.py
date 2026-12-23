"""Replay the second vertical compression and its local edits."""
import argparse
import hashlib
import json
import subprocess
from pathlib import Path

from replay import check, combine, read_goal, read_seed, rows, step, trace
from target import write_goal

HERE = Path(__file__).resolve().parent
CASES = (
    ("square_east", (0, 1, -2, 8, 580, 21, 66, 2, 6100000, 8, 2,
                     6150, 6390, 4200, 4690, 0, 5200, 41, 1, 360000, 2440, 3500, 130, 780)),
    ("square_west", (0, -1, 1, 8, 590, 23, 19, 2, 520000, 0, 0, 0, 0, 0, 0, 1)),
)
DIGEST = "7186f3fc9a4891afa3a797e78046d9cfee66501bbe180e0c2e7defbd2fbd97dd"


def reduce(work, donor, goal):
    _, _, initial = read_seed(donor)
    target, required = read_goal(goal)
    final, mask = read_goal(work / "0_0.goal")
    history = rows(HERE / "square_reductions.txt")
    check(len(history) == 69, "Wrong edit count")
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
    check(not unseen and last_read == 10710, "Unexpected first-read times")
    check((t, x, y, d, cost) == (16045, 18, 1, 1, 133), "Wrong final seed")
    for _ in range(4592):
        pose = step(pose, board)
    check(pose == final and all((p in board) == bit for p, bit in mask.items()),
          "Two-lap comparison failed")
    payload = {"black": sorted(initial), "pos": (x, y), "dir": "NESW"[d]}
    digest = hashlib.sha256(json.dumps(payload, sort_keys=True, separators=(",", ":")).encode())
    check(digest.hexdigest() == DIGEST, "Seed digest mismatch")
    ordered = sorted(initial, key=lambda p: (p[1], p[0]))
    with (work / "square133.in").open("w") as f:
        print(t, x, y, d, cost, file=f)
        for p in ordered:
            print(*p, file=f)
    data = dict(black=ordered, pos=[x, y], heading=d, steps=t + 4592, k=0)
    path = work / "square133.json"
    path.write_text(json.dumps(data, separators=(",", ":")) + "\n")
    print(f"{path}  {cost} marks, all read by step {last_read}, "
          f"signed comparison {t}, original comparison {t + 4592}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("work", type=Path, help="Output directory of demo.py and short.py")
    parser.add_argument("--search", type=Path, help="Compiled search executable")
    args = parser.parse_args()
    work = args.work.resolve()
    check(work != HERE / "examples", "Use a separate work directory")
    donor = work / "temporal135.in"
    trace(donor, work / "-2_-1.goal")
    goal = work / "-2_-2.goal"
    write_goal(args.reference, goal, -2, -2)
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
    result = work / "square218.in"
    combine(goal, donor, examples / "square_east", examples / "square_west", result)
    reduce(work, result, goal)


if __name__ == "__main__":
    main()
