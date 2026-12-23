"""Replay the local edits of the (−2,−1) temporal contraction."""
from pathlib import Path
import sys

from replay import check, read_goal, read_seed, rows, step


def run(work):
    work = Path(work)
    duration, start, initial = read_seed(work / "temporal212.in")
    target, required = read_goal(work / "-2_-1.goal")
    lifted, mask = read_goal(work / "0_1.goal")
    history = rows(Path(__file__).with_name("short_reductions.txt"))
    for i, (t, x, y, d, cost, k, *values) in enumerate(history, 1):
        changes = set(zip(values[::2], values[1::2]))
        check(len(changes) == k and len(values) == 2 * k, f"Bad edit {i}")
        previous = set(initial)
        initial ^= changes
        check(0 < t < 200000 and len(initial) == cost and d in range(4), f"Bad header {i}")
        pose, board = (x, y, d), set(initial)
        if i == 61:
            # Two white turns add both marks and recover the previous state.
            state = set(initial)
            check(t == duration + 2 and step(step(pose, state), state) == start and
                  state == previous, "Two-step predecessor mismatch")
        duration, start = t, pose
        unseen, last_read = set(initial), 0
        for j in range(t):
            if pose[:2] in unseen:
                unseen.remove(pose[:2])
                last_read = j + 1
            pose = step(pose, board)
        check(pose == target, f"Pose mismatch at {i}")
        check(all((p in board) == bit for p, bit in required.items()), f"Color mismatch at {i}")
        if i in (61, len(history)):
            check(not unseen, "Some black marks were never read")
            for _ in range(4720):
                pose = step(pose, board)
            check(pose == lifted and all((p in board) == bit for p, bit in mask.items()),
                  "Two-lap comparison failed")
            output = work / f"temporal{cost}.in"
            with output.open("w") as f:
                print(t, *start, len(initial), file=f)
                for p in sorted(initial, key=lambda p: (p[1], p[0])):
                    print(*p, file=f)
            print(f"{output}  {i} edits, {cost} marks, all read by step {last_read}, "
                  f"signed comparison {t}, rectangular comparison {t + 4720}")
    check(len(history) == 63 and duration == 17552 and len(initial) == 134,
          "Unexpected final result")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Expected output directory of demo.py")
    run(sys.argv[1])
