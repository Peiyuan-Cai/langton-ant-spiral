"""Replay the 116-cell text grid independently of the other ant simulators.

The three word literals come from Lean. The board and moves use row and
column coordinates throughout. Only reported poses use the paper frame.
"""

import ast
from hashlib import sha256
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1] / "lean"


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def load_board():
    header, *rows = (HERE / "board.txt").read_text(encoding="ascii").splitlines()
    check(header == "26 32 1", "Unexpected head or direction")
    check(len(rows) == 40, "Unexpected grid height")
    check(all(len(row) == 34 and set(row) <= {".", "X"} for row in rows), "Bad row")
    black = {
        (i, j) for i, row in enumerate(rows) for j, c in enumerate(row) if c == "X"
    }
    check(len(black) == 116 and (26, 32) not in black, "Wrong population or head color")

    points = sorted((j - 16, 23 - i) for i, j in black)
    seed = json.loads((HERE / "seed.json").read_text(encoding="utf-8"))
    check(seed["pos"] == [16, -3] and seed["heading"] == 1, "Wrong pose in JSON")
    check((seed["steps"], seed["x"], seed["y"]) == (22401, 1, 0), "Wrong checkpoint")
    check(points == sorted(map(tuple, seed["black"])), "Grid and JSON disagree")

    source = (LEAN / "EastSeed/Input.lean").read_text(encoding="utf-8")
    literal = source.split("input := ", 1)[1].split("  start :=", 1)[0]
    check(points == ast.literal_eval(literal), "Grid and Lean coordinates disagree")
    return black


def blocks():
    source = (LEAN / "Corner/Record.lean").read_text(encoding="utf-8")

    def word(key):
        match = re.search(r"def " + key + r'Data := encode "([RL]+)"', source)
        check(match, f"Missing {key} word")
        return match[1]

    b, v, a = map(word, ("short", "lane", "long"))
    check((len(b), len(v), len(a)) == (303, 32, 363), "Unexpected block lengths")
    return b, v, a


# Laps from the comparison, keyed to steps, population and ASCII turn digest.
CHECKPOINTS = {
    0: (22401, 1995, "972f957add2e21558c0c59df57688b44dfd3f4d7cc334b4d03697d690181b77b"),
    20: (97761, 4635, "3629d60c73c6312084f38c33c241d8b8d1bd4541665e458c057258a45a65e80a"),
    128: (1389441, 18891, "ded61c2ff891bedbde4cbe9f6fd145fb9c010e52ac40e860501b13851648d5cc"),
}


def main():
    ink = load_board()
    b, v, a = blocks()
    row, col, dr, dc = 26, 32, 0, 1
    pending = ink.copy()
    time = last = 0
    turns = sha256()

    def step():
        nonlocal row, col, dr, dc, time
        site = row, col
        if site in ink:
            ink.remove(site)
            dr, dc = -dc, dr
            turn = "L"
        else:
            ink.add(site)
            dr, dc = dc, -dr
            turn = "R"
        row, col = row + dr, col + dc
        time += 1
        turns.update(turn.encode("ascii"))
        return turn

    def checkpoint(n):
        point = col - 16, 23 - row
        check(point == (-10 - 2 * n, 40 + 2 * n) and (dr, dc) == (-1, 0), "Wrong pose")

        if n in CHECKPOINTS:
            steps, count, digest = CHECKPOINTS[n]
            check((time, len(ink)) == (steps, count), "Wrong step or population")
            check(turns.hexdigest() == digest, "Wrong turn digest")
            print(f"{time} turns, {n} full laps, {len(ink)} marks, {point} north")
            print("Turn SHA-256", digest)

    for _ in range(11561):
        if (row, col) in pending:
            pending.remove((row, col))
            last = time + 1
        step()
    check(not pending and last == 9300, "Wrong prefix")
    print("116 initial marks, last first read at step", last)
    # n = 0 is the formal comparison. Negative n checks the five preceding laps.
    checkpoint(-5)
    for n in range(-5, 128):
        expected = (
            b + v * (11 + n) + b + v * (10 + n) + b + v * (9 + n) + a + v * (10 + n)
        )
        for symbol in expected:
            if step() != symbol:
                raise ValueError(f"Wrong turn at step {time}")
        checkpoint(n + 1)


if __name__ == "__main__":
    main()
