"""Render certified rectangles, their lap traces and the square comparison."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from render import BLUE, Canvas, HAIR, INK, RED, SOFT, TEAL
from rectangles.check import certify, compare, load
from verify import ROOT, load_seed, require, run


def board_picture(name, seed, caption=None):
    count = len(seed.black)
    title = f"{count} black cells"
    c = Canvas(
        960, 968, title, "Black cells, starting position, and heading. North is up."
    )
    c.text(80, 43, title, 30, INK, 700)
    c.text(80, 80, caption or f"Initial board for the {name} spiral", 21, SOFT)
    heading = ("NORTH", "EAST", "SOUTH", "WEST")[seed.heading]
    pointer = "▲▶▼◀"[seed.heading]
    c.text(880, 43, f"{pointer}   {seed.pos}    {heading}", 21, RED, 700, "end", 1)
    c.text(880, 80, "The ant starts on white.", 21, SOFT, anchor="end")
    require(
        0 <= seed.heading < 4 and seed.pos not in seed.black, "Unexpected starting pose"
    )
    c.field(80, 114, 800, 71, [(INK, seed.black)], seed.pos, grid=5, heading=seed.heading)
    c.save(f"{name}.svg")


def lap(seed, t, x, y):
    current, *_ = certify(seed, t, x, y)
    compare(current, x, y, 1)
    corners, horizontal, vertical = set(), set(), set()
    for i, rep in enumerate((11 + y, 9 + x, 9 + y, 9 + x)):
        current, visits, _ = run(current, 363 if i == 3 else 303)
        corners.update(visits)
        current, visits, _ = run(current, 32 * rep)
        (horizontal if i % 2 else vertical).update(visits)
    return [(BLUE, corners), (RED, horizontal), (TEAL, vertical)]


def panel(c, x0, title, data):
    initial, t, x, y = data
    start = (-8 - 2 * x, 40 + 2 * y)
    layers = lap(*data)
    c.text(x0, 45, title, 27, INK, 700)
    c.text(x0, 82, f"{len(initial.black)} cells   ·   join at step {t:,}", 20, SOFT)
    c.field(x0, 110, 440, 101, layers, start)
    c.text(
        x0 + 220,
        588,
        f"({x}, {y})     ·     {2488 + 64 * (x + y):,} turns",
        21,
        INK,
        700,
        "middle",
    )
    c.text(
        x0 + 220,
        621,
        f"Signed difference   {x - y:+}".replace("+0", "0"),
        20,
        SOFT,
        anchor="middle",
    )
    for i, (a, b, label, color) in enumerate(
        ((9 + x, 9 + x, "North and south", RED), (11 + y, 9 + y, "West and east", TEAL))
    ):
        q = 665 + 37 * i
        c.rect(x0, q - 16, 16, 16, color)
        c.text(x0 + 27, q, label, 20, INK)
        c.text(x0 + 440, q, f"{a} and {b}", 20, INK, 700, "end")


if __name__ == "__main__":
    wide, tall = load("wide"), load("tall")
    board_picture("wide", wide[0])
    board_picture("tall", tall[0])
    board_picture("narrow", load("narrow")[0])
    board_picture("slim", load("slim")[0])
    board_picture("deep", load("deep")[0])
    board_picture("flat", load("flat")[0])
    board_picture("east", load("east")[0], "Initial board for the (1, 0) spiral")
    b, t, k = load_seed(ROOT / "records/152/seed.json")
    c = Canvas(
        1496,
        804,
        "Three different spiral turn sequences",
        "One full lap from each certified join on the same scale. Horizontal and vertical "
        "runs have different numbers of repeats. Each marker points north.",
    )
    for left, label, data in (
        (32, "Tall", tall),
        (528, "Square", (b, t, k, k)),
        (1024, "Wide", wide),
    ):
        panel(c, left, label, data)
    c.rule(32, 738, 1464, 738, HAIR)
    c.text(
        748,
        778,
        "Numbers count 32-turn connectors. Blue marks the corner blocks. "
        "Each side gains one connector per lap.",
        20,
        SOFT,
        anchor="middle",
    )
    c.save("rectangles.svg")
