"""Slide a splice between the blank ant and a signed spiral, checking both boards."""
import argparse
import contextlib
import io
import json
from pathlib import Path

from rect_examples import Examples, demand
from rect_release import Walk, future
from startup import BOARD, check, step, undo


def slide(prefix, word, j):
    while prefix and j and prefix[-1] == word[j-1]:
        prefix = prefix[:-1]
        j -= 1
    return prefix, j


def splice(walk, prefix, j):
    """Least black set for this exact word, or None if a color conflicts."""
    check(0 <= j <= len(walk.word), "cut outside the simulated prefix")
    suffix = list(zip(walk.poses[j:], walk.word[j:]))
    black = demand(walk.full, suffix)
    seen = {p[0] for p, _ in suffix}
    pose = walk.poses[j]
    for c in reversed(prefix):
        pose = undo(pose, c)
        q = pose[0]
        required = q in seen or future(q, *walk.regular, walk.calc.footprint)
        if required and ((q in black) != (c == "R")):
            return None
        if c == "L":
            black.add(q)
        else:
            black.discard(q)
        seen.add(q)
    return pose, black


def blank(n):
    pose, cells, letters = ((0, 0), 0), set(), []
    for _ in range(n):
        pose, c = step(cells, pose)
        letters.append(c)
    return "".join(letters)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--board", type=Path, default=BOARD)
    ap.add_argument("--save", type=Path, help="write the resulting rectangular JSON")
    args = ap.parse_args()
    with contextlib.redirect_stdout(io.StringIO()):
        calc = Examples(args.board, cover=True)
    walk = Walk(calc, -7, -7)
    prefix, j = blank(5), 92
    small, k = slide(prefix, walk.word, j)
    check((small, k) == ("RR", 89), "unexpected stopping cut")
    check(prefix + walk.word[j:] == small + walk.word[k:], "different turn words")
    left, right = splice(walk, prefix, j), splice(walk, small, k)
    check(left is not None and left == right, "different or infeasible reconstructions")
    pose, marks = left
    check(len(marks) == 474, "wrong demand")
    check(any(row["j"] == k for row, _ in walk.released()), "site is not released")
    check(splice(walk, "L", 90) is None, "unreleased opposite turn was accepted")
    data = calc.check_join(marks, pose, prefix + walk.word[j:], *walk.regular)
    print(f"{prefix} at offset {j} slides to {small} at offset {k}")
    print(f"Both cuts give {len(marks)} marks at {pose}. The guard is clear.")
    print("Rejected the opposite turn at offset 90.")
    if args.save:
        args.save.write_text(json.dumps(data)+"\n", encoding="utf-8")


if __name__ == "__main__":
    main()
