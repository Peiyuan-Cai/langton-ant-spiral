"""Render the two 144-cell boards and their certified horizontal splice."""

import sys
from pathlib import Path

from render import Canvas, INK, TEAL, BLUE, RED, HAIR, SOFT
from verify import ROOT, load_seed, require

sys.path.insert(0, str(ROOT / "search/mosaic"))
from fusion import START, CUT, SOUTH_EDITS, replay


def initial(n):
    board, t, k = load_seed(ROOT / "records" / str(n) / "seed.json")
    require((*board.pos, board.heading) == START and k == 0, "Unexpected frame")
    return set(board.black), t


def main():
    a, ta = initial(144)
    b = initial(145)[0] ^ SOUTH_EDITS
    tb = 20914
    c, tc = initial(143)
    upper = {p for p in a if p[1] >= CUT}
    lower = {p for p in b if p[1] < CUT}
    word, first = replay(a, ta)
    other, second = replay(b, tb)
    final, actual = replay(c, tc)
    require(word == other == final and len(word) == 129, "Crossing lists differ")
    require(actual == [second[0], first[1]], "Departure histories differ")
    require(c == upper | lower and (len(upper), len(lower)) == (45, 98), "Wrong splice")

    g = Canvas(
        1500,
        692,
        "A splice saving one mark",
        "The first two boards have 144 black cells. Use the 45 blue marks above the line from the left board and the 98 green marks below it from the middle board.",
    )
    g.text(28, 44, "One crossing list, two interchangeable halves", 32, INK, 700)
    g.text(
        28,
        83,
        "The walks cross between rows 10 and 11 in the same order, at the same positions and with the same headings.",
        21,
        SOFT,
    )
    for i, (marks, t, label, subtitle) in enumerate(
        (
            (a, ta, "144   /   Keep the top", "45 marks   ·   8,394 steps"),
            (b, tb, "144   /   Keep the bottom", "98 marks   ·   13,036 steps"),
            (c, tc, "143   /   Joined board", "143 marks   ·   21,430 steps"),
        )
    ):
        left = 28 + 498 * i
        g.text(left, 139, label, 25, INK, 700)
        g.text(left, 174, subtitle, 21, SOFT)
        layers = (
            [(BLUE, upper), (HAIR, marks - upper)]
            if i == 0
            else [(TEAL, lower), (HAIR, marks - lower)]
            if i == 1
            else [(BLUE, upper), (TEAL, lower)]
        )
        g.field(left, 196, 446, 62, layers, (19, 1))
        y = 196 + 223 - (10.5 - 3.5) * 446 / 62
        g.add(
            f'<path d="M{left} {y}h446" stroke="{RED}" stroke-width="2" stroke-dasharray="8 5"/>'
        )
        g.text(
            left + 223, 675, f"Full walk   ·   {t:,} steps", 19, SOFT, anchor="middle"
        )
    g.save("crossing.svg")


if __name__ == "__main__":
    main()
