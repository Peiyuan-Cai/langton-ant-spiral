"""Show the two local constructions on the way to the 152-cell square seed."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from render import BLUE, Canvas, FIELD, HAIR, INK, RED, SOFT, TEAL
from records.check import advance
from records.contract import contract, rotate
from verify import ROOT, check, load_seed, read_json, require

RECORDS = ROOT / "records"
SIDES = ("north", "east", "south", "west")


def mark_band(point, side, edit):
    u, v = rotate(point, side)
    if v <= 0:
        return False
    a, b = edit["columns"]
    for row, lo, hi in edit.get("bends", []):
        if v >= row:
            a, b = lo, hi
    return a - 2 <= u <= b + 2


def geometry(c):
    a, _, k = load_seed(RECORDS / "159/seed.json")
    changes = (RECORDS / "158/history.jsonl").read_text().splitlines()
    b, delay = advance(a, read_json(changes[0]))
    edit = read_json(changes[1])["contract"]
    d, t, lap = contract(b, delay, k, edit)
    check(b, delay, k)
    check(d, t, lap)
    require((len(b.black), len(d.black)) == (161, 171), "Wrong seam input")
    cells = {(x, y) for y in range(-29, 36) for x in range(-32, 33)}
    strips = {p for p in cells if any(mark_band(p, s, edit[key]) for s, key in enumerate(SIDES))}
    inserted = {rotate((u, v - 2), -s)
                for s, key in enumerate(SIDES) for u, v in edit[key]["add"]}
    require(inserted <= d.black, "A new mark disappeared")
    for x, title, board, steps, layers, label, col in (
        (28, "Before contraction", b, delay,
         [("#deebf5", strips), (INK, b.black - strips), (RED, b.black & strips)],
         f"{len(b.black & strips)} marks in the strips", RED),
        (510, "After contraction", d, t,
         [(INK, d.black - inserted), (TEAL, inserted)],
         f"{len(inserted)} inserted, 2 more removed", TEAL),
    ):
        c.text(x, 51, title, 27, INK, 700)
        c.text(x, 89, f"{len(board.black)} marks  ·  {steps:,} steps", 21, SOFT)
        c.field(x, 115, 442, 65, layers, board.pos)
        c.rect(x, 586, 17, 17, col)
        c.text(x + 29, 602, label, 21, INK)


def window(c):
    a, first, _ = load_seed(RECORDS / "156/seed.json")
    b, last, _ = load_seed(RECORDS / "155/seed.json")
    require((len(a.black - b.black), len(b.black - a.black)) == (3, 2), "Window changed")
    c.text(1008, 51, "A later local edit", 27, INK, 700)
    c.text(1008, 89, "9 × 4 window  ·  667 possibilities", 21, SOFT)
    for top, board, color, t in ((159, a, RED, first), (407, b, TEAL, last)):
        c.text(1008, top - 14, f"{len(board.black)} marks  ·  {t:,} steps", 20, BLUE, 700)
        for j in range(4):
            c.text(1046, top + 42 * j + 28, str(-12 - j), 17, SOFT, anchor="end")
            for i in range(9):
                fill = color if (17 + i, -12 - j) in board.black else FIELD
                c.rect(1058 + i * 42, top + j * 42, 42, 42, fill, HAIR)
                if not j:
                    c.text(1079 + i * 42, top + 191, str(17 + i), 17, SOFT, anchor="middle")
    c.rule(980, 115, 980, 601, HAIR)


if __name__ == "__main__":
    canvas = Canvas(1480, 639, "Two methods of reducing the seed",
                    "Bent strips in blue, followed by the only successful layout in a local scan.")
    geometry(canvas)
    window(canvas)
    canvas.save("seams.svg")
