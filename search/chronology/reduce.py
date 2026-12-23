"""Replay the stored chain of local edits following the temporal construction."""
import sys
from pathlib import Path

from replay import check, read_goal, read_seed, rows, step


def reduce(seed, goal, output, earlier=None, shifted=None):
    _, start, initial = read_seed(seed)
    target, required = read_goal(goal)
    history = rows(Path(__file__).with_name("reductions.txt"))
    for i, (t, cost, k, *values) in enumerate(history, 1):
        changes = set(zip(values[::2], values[1::2]))
        check(len(changes) == k and len(values) == 2 * k, f"Bad edit {i}")
        initial ^= changes
        check(0 < t < 200000 and len(initial) == cost, f"Bad header {i}")
        pose, board = start, set(initial)
        for _ in range(t):
            pose = step(pose, board)
        check(pose == target, f"Pose mismatch at {i}")
        check(all((p in board) == bit for p, bit in required.items()), f"Color mismatch at {i}")
    with Path(output).open("w") as f:
        print(t, *start, len(initial), file=f)
        for p in sorted(initial, key=lambda p: (p[1], p[0])):
            print(*p, file=f)
    print(f"{len(history)} edits, {len(initial)} marks at {t} steps")
    if earlier:
        previous = initial - {(20, 0), (21, 0)}
        check(len(previous) + 2 == len(initial), "Missing trigger")
        origin = (20, 0, 0)
        state = set(previous)
        two_steps = step(step(origin, state), state)
        check(two_steps == start and state == initial, "Two-step predecessor mismatch")
        with Path(earlier).open("w") as f:
            print(t + 2, *origin, len(previous), file=f)
            for p in sorted(previous, key=lambda p: (p[1], p[0])):
                print(*p, file=f)
        print(f"Two earlier steps, {len(previous)} marks at {t+2} steps")


    if shifted:
        check(earlier is not None, "Missing predecessor")
        changed = previous ^ {(17, -1), (22, -5), (18, -2)}
        check(len(changed) == len(previous) - 1, "Unexpected cost")
        origin = (17, -1, 0)
        pose, state = origin, set(changed)
        for _ in range(t + 12):
            pose = step(pose, state)
        check(pose == target, "Shifted pose mismatch")
        check(all((p in state) == bit for p, bit in required.items()), "Shifted color mismatch")
        with Path(shifted).open("w") as f:
            print(t + 12, *origin, len(changed), file=f)
            for p in sorted(changed, key=lambda p: (p[1], p[0])):
                print(*p, file=f)
        print(f"Changed start, {len(changed)} marks at {t+12} steps")


if __name__ == "__main__":
    if len(sys.argv) not in (4, 5, 6):
        raise SystemExit("Expected temporal199.in target.goal output.in [earlier.in [shifted.in]]")
    reduce(*sys.argv[1:])
