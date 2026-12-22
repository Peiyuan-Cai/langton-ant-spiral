"""Replay the donor, each edited half and the joined seed using integer coordinates."""
from dataclasses import dataclass
from pathlib import Path
import sys

from target import advance


def check(condition, message):
    if not condition:
        raise ValueError(message)


def rows(path):
    return [tuple(map(int, row.split()))
            for row in Path(path).read_text().splitlines() if row.strip()]


def step(pose, board):
    point = pose[:2]
    bit = int(point in board)
    board.symmetric_difference_update({point})
    return advance(*pose, bit)


def read_seed(path):
    (duration, x, y, d, count), *marks = rows(path)
    check(0 < duration < 200000 and d in range(4), "Invalid input pose or time")
    check(len(marks) == count == len(set(marks)), "Duplicate or missing marks")
    check(all(len(p) == 2 for p in marks), "Invalid mark")
    return duration, (x, y, d), set(marks)


def read_goal(path):
    (x, y, d, count), *colors = rows(path)
    mask = {(u, v): bit for u, v, bit in colors}
    check(len(mask) == count == len(colors), "Duplicate or missing requirements")
    check(all(bit in (0, 1) for bit in mask.values()), "Invalid requirement")
    return (x, y, d), mask


def trace(path, target=None):
    n, start, board = read_seed(path)
    poses = [start]
    for _ in range(n):
        poses.append(step(poses[-1], board))
    if target:
        pose, mask = read_goal(target)
        check(poses[-1] == pose, "Final pose")
        check(all((p in board) == v for p, v in mask.items()), "Final color")
    return poses


@dataclass
class Patch:
    axis: int
    side: int
    cut: int
    center: int
    duration: int
    cells: set
    start: tuple | None

    def inside(self, pose):
        return pose[self.axis] * self.side > self.cut

    def layer(self, pose):
        return int(pose[1 - self.axis] < self.center)

    def shift(self, pose, layer):
        check(layer in (0, 1), "Invalid layer")
        moved = list(pose)
        moved[1 - self.axis] += 2 if layer else -2
        return tuple(moved)


def replay_half(goal_path, donor, prefix):
    poses = trace(donor)
    goal, required = read_goal(goal_path)
    (axis, side, cut, center, begin, layer), *edits = rows(str(prefix) + ".plan")
    (c, m, x, y, d, delay, n), *cells = rows(str(prefix) + ".half")
    check(axis in (0, 1) and side in (-1, 1), "Bad half geometry")
    check((c, m) == (cut, center), "Inconsistent geometry")
    check(len(cells) == len(set(cells)) == n, "Inconsistent half cost")
    part = Patch(axis, side, cut, center, delay, set(cells), None)
    check(all(len(p) == 2 and part.inside(p) for p in cells), "Mark outside half")
    check(0 <= begin < len(poses) - 1, "Invalid first source time")
    check((x, y, d) == part.shift(poses[begin], layer), "Incorrect half pose")
    if part.inside(poses[0]):
        part.start = x, y, d

    intervals = []
    for t, pose in enumerate(poses[:-1]):
        if not part.inside(pose):
            continue
        if not intervals or intervals[-1][1] + 1 != t:
            intervals.append([t, t])
        intervals[-1][1] = t
    check(intervals, "No departures in half")
    if part.start:
        check(begin <= intervals[0][1], "Skipped first excursion")
    else:
        check(begin == intervals[0][0] and layer == part.layer(poses[begin]),
              "Not the first entrance")

    board = set(cells)
    used = next_edit = 0
    for lo, hi in intervals:
        if lo:
            t = lo
            layer = part.layer(poses[t])
        else:
            t = begin
        pose = part.shift(poses[t], layer)
        while t <= hi:
            check(pose == part.shift(poses[t], layer), "Incoming pose at donor time " + str(t))
            if next_edit < len(edits) and edits[next_edit][0] == t:
                left, before, right, after, length = edits[next_edit]
                check(t <= right <= hi and before == layer, "Interval or layer mismatch")
                check(0 < length <= 64, "Bad replacement length")
                check((right - t + 1 - length) % 4 == 0, "Duration congruence")
                next_edit += 1
            else:
                right, after, length = t, layer, 1
            for _ in range(length):
                check(part.inside(pose), "Premature exit")
                pose = step(pose, board)
                used += 1
            t = right + 1
            layer = after
            check(pose == part.shift(poses[t], layer), "Outgoing pose at donor time " + str(t))
        check(layer == part.layer(poses[t]), "Exit layer")
        if not part.inside(poses[t]):
            check(not part.inside(pose), "Missing exit")
        else:
            check(t == len(poses) - 1 and pose == goal, "Bad endpoint in half")
    check(next_edit == len(edits), "Unconsumed edits")
    check(used == sum(hi - lo + 1 for lo, hi in intervals) + delay, "Wrong delay")
    check(all((p in board) == bit for p, bit in required.items() if part.inside(p)),
          "Wrong final color in half")
    print(f"{prefix}  {n} marks, {len(intervals)} excursions, {used} steps, {len(edits)} edits")
    return part


def combine(goal_path, donor, positive, negative, output):
    a = replay_half(goal_path, donor, positive)
    b = replay_half(goal_path, donor, negative)
    check(a.axis == b.axis and (a.side, b.side) == (1, -1), "Directions must be opposite")
    check(a.cut + b.cut == -1 and a.center == b.center, "Boundary mismatch")
    check(bool(a.start) != bool(b.start), "Ambiguous start")
    duration = read_seed(donor)[0] + a.duration + b.duration
    start = a.start or b.start
    initial = a.cells | b.cells
    pose, board = start, set(initial)
    for _ in range(duration):
        pose = step(pose, board)
    target, required = read_goal(goal_path)
    check(pose == target and all((p in board) == bit for p, bit in required.items()),
          "Combined seed misses target")
    with Path(output).open("w") as f:
        print(duration, *start, len(initial), file=f)
        for p in sorted(initial, key=lambda p: (p[1], p[0])):
            print(*p, file=f)
    print(f"{output}  {len(initial)} marks, {duration} steps, {start} to {pose}")


if __name__ == "__main__":
    if len(sys.argv) == 4:
        replay_half(*sys.argv[1:])
    elif len(sys.argv) == 6:
        combine(*sys.argv[1:])
    else:
        raise SystemExit("Expected goal donor positive [negative output.in]")
