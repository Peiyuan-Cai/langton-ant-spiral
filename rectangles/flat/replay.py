"""Replay the 126-cell text grid independently of the other ant simulators.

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
    check(header == "25 36 1", "Unexpected head or direction")
    check(len(rows) == 39, "Unexpected grid height")
    check(all(len(row) == 37 and set(row) <= {".", "X"} for row in rows), "Bad row")
    black = {
        (i, j) for i, row in enumerate(rows) for j, c in enumerate(row) if c == "X"
    }
    check(len(black) == 126 and (25, 36) not in black, "Wrong population or head color")

    points = sorted((j - 18, 22 - i) for i, j in black)
    seed = json.loads((HERE / "seed.json").read_text(encoding="utf-8"))
    check(seed["pos"] == [18, -3] and seed["heading"] == 1, "Wrong pose in JSON")
    check((seed["steps"], seed["x"], seed["y"]) == (23405, 2, 0), "Wrong checkpoint")
    check(points == sorted(map(tuple, seed["black"])), "Grid and JSON disagree")

    source = (LEAN / "FlatSeed/Input.lean").read_text(encoding="utf-8")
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


def main():
    ink = load_board()
    b, v, a = blocks()
    row, col, dr, dc = 25, 36, 0, 1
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
        point = col - 18, 22 - row
        check(point == (-12 - 2 * n, 40 + 2 * n) and (dr, dc) == (-1, 0), "Wrong pose")
        if n in (0, 20, 128):
            print(f"{time} turns, {n} full laps, {len(ink)} marks, {point} north")
            print("Turn SHA-256", turns.hexdigest())

    for _ in range(23405):
        if (row, col) in pending:
            pending.remove((row, col))
            last = time + 1
        step()
    check(not pending and last == 9390 and len(ink) == 2069, "Wrong prefix")
    print("126 initial marks, last first read at step", last)
    checkpoint(0)
    for n in range(128):
        expected = (
            b + v * (11 + n) + b + v * (11 + n) + b + v * (9 + n) + a + v * (11 + n)
        )
        for symbol in expected:
            if step() != symbol:
                raise ValueError(f"Wrong turn at step {time}")
        checkpoint(n + 1)
    check(time == 1398637 and len(ink) == 18965, "Wrong final state")


if __name__ == "__main__":
    main()
