"""Show three exact turn demands on a common spatial scale."""
from pathlib import Path
import sys

from render import Canvas, INK, RED, SOFT, TEAL

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "bounds"))
from rect_examples import Examples, entrance
from startup import BOARD, check


def draw():
    a = Examples(BOARD)
    c = Canvas(
        1472,
        728,
        "Three lap entrances on the same scale",
        "The smallest square entrance, an intermediate one and the reference. "
        "The arrow indicates the ant just before its first move.",
    )
    c.text(40, 49, "Three entrances to the square spiral", 31, INK, 700)
    c.text(1432, 48, "▲  NORTH", 19, RED, 700, "end", 1)
    c.text(40, 86, "Every marked site will be read. A different start can build the required marks along the way.", 22, SOFT)
    for i, u in enumerate((-8, -4, 0)):
        left = 40 + 476 * i
        pose, _ = entrance(u, u)
        seed = a.signed(u, u)
        marks = seed["black"]
        cheap = len(a.startup(u, u, 89, "")["black"])
        check(len(marks) == 741 + 32 * u and cheap == len(marks) - 10, "wrong minimum")
        c.text(left, 145, f"({u}, {u})".replace("-", "−"), 25, INK, 700)
        c.text(left + 440, 145, f"{len(a.word(u, u)):,} steps in this lap", 19, SOFT, anchor="end")
        c.field(left, 170, 440, 97, [(INK, marks)], pose)
        for y, label, cost, color in [
            (655, "At the entrance", len(marks), INK),
            (693, "At turn offset 89", cheap, TEAL),
        ]:
            c.text(left, y, label, 22, color)
            c.text(left + 440, y, f"{cost} cells", 22, color, 700, "end")
    c.save("entrances.svg")


if __name__ == "__main__":
    draw()
