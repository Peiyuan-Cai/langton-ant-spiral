"""Replay the reverse beam and all patches at the smallest signed pair."""
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from rect_examples import Examples, entrance
from startup import BOARD, check, partner, step, undo


class Smallest:
    def __init__(self, board):
        self.calc = Examples(board, cover=True)
        self.word, trace, u, v = self.calc.prefix(-8, -8)
        check((u, v, len(self.word)) == (0, 0, 15296), "incorrect checkpoint")
        # The first read takes precedence over the later reference grid.
        self.forced = {q: 1 for q in self.calc.grid}
        for (q, _), turn in reversed(trace):
            self.forced[q] = int(turn == "L")
        check(sum(self.forced.values()) == 485, "incorrect entrance population")

    def value(self, q):
        """Return 0 or 1 for a required color, and 2 for an unread site."""
        if q in self.forced:
            return self.forced[q]
        seen = set()
        while q not in seen:
            if q in self.calc.footprint:
                return 0
            seen.add(q)
            q = partner(q)
        return 2

    def mask(self, path):
        with path.open("w", encoding="ascii") as out:
            for y in range(-63, 64):
                for x in range(-63, 64):
                    print(x, y, self.value((x, y)), file=out)

    def reverse(self):
        # A bit prescribes the earlier color only at a still-free site.
        bits = (HERE / "choices.txt").read_text(encoding="ascii").strip()
        check(len(bits) == 301 and set(bits) == {"0", "1"}, "invalid choices")
        i, state = 0, self.forced.copy()
        pose = entrance(-8, -8)
        for _ in range(3205):
            q = undo(pose, "R")[0]
            if q not in state:
                state[q] = self.value(q)
            if state[q] == 2:
                check(i < len(bits), "missing reverse choice")
                before = int(bits[i])
                i += 1
            else:
                before = 1 - state[q]
            state[q] = before
            pose = undo(pose, "L" if before else "R")
        marks = {q for q, b in state.items() if b == 1}
        check(i == len(bits) and len(marks) == 306, "wrong beam endpoint")
        check(pose == ((-12, 23), 1), "wrong beam pose")
        return pose, marks

    def verify(self, pose, marks, delay):
        now, p = marks.copy(), pose
        prior = []
        for _ in range(delay):
            p, turn = step(now, p)
            prior.append(turn)
        check(p == entrance(-8, -8), "wrong signed join pose")
        return self.calc.check_join(marks, pose, "".join(prior) + self.word, 0, 0)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--board", type=Path, default=BOARD)
    ap.add_argument("--mask", type=Path, help="write the optimizer's input mask")
    ap.add_argument("--compare", type=Path, help="check the optimizer's 306-cell output")
    ap.add_argument("--save", type=Path, help="save the final regular checkpoint JSON")
    args = ap.parse_args()
    calc = Smallest(args.board)
    if args.mask:
        calc.mask(args.mask)
    pose, marks = calc.reverse()
    if args.compare:
        lines = args.compare.read_text(encoding="ascii").splitlines()
        check(lines[0] == "3205 -12 23 1 306" and len(lines) == 307, "wrong header")
        other = {tuple(map(int, line.split())) for line in lines[1:]}
        check(other == marks, "beam result differs")
    calc.verify(pose, marks, 3205)
    print("Verified 301 reverse choices, 306 initial marks and 3,205 preliminary turns.")
    lines = (HERE / "edits.jsonl").read_text(encoding="ascii").splitlines()
    check(len(lines) == 53, "incorrect length of patch history")
    for line in lines:
        edit = json.loads(line)
        remove = set(map(tuple, edit["remove"]))
        add = set(map(tuple, edit["add"]))
        check(remove <= marks and not (add & marks), "inconsistent patch")
        marks = (marks - remove) | add
        data = calc.verify(pose, marks, edit["steps"])
    check((len(marks), data["steps"], data["x"], data["y"]) == (271, 19645, 0, 0),
          "wrong final result")
    print("Verified 53 patches and every intervening infinite continuation.")
    print("271 initial marks join (-8,-8) in 4,349 turns and (0,0) in 19,645.")
    if args.save:
        args.save.write_text(json.dumps(data) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
