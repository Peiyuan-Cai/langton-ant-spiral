"""A reduced rectangular start and two states on its certified trajectory."""
from compare_spirals import load, certify
from render import Canvas, INK, SOFT, TEAL
from verify import require, run


def draw(name):
    seed, t, x, y = load(name)
    join, target, _, _, _, last = certify(seed, t, x, y)
    elapsed = sum(2488 + 64 * (x + y + 2 * i) for i in range(20))
    later, _, _ = run(join, elapsed)
    require(later.pos == (-8 - 2 * (x + 20), 40 + 2 * (y + 20)), "Wrong later pose")
    n = len(seed.black)
    c = Canvas(
        1512, 640, f"The {n}-cell rectangular spiral",
        "Initial board, formal comparison and state after twenty more laps. "
        "Teal marks cells shared with the rectangular reference at the comparison.",
    )
    for col, (board, span, time, title, note) in enumerate((
        (seed, 71, 0, f"{n} initial marks", f"All read by step {last:,}"),
        (join, 111, t, "Certified comparison", f"Teal marks all {len(target)} required black cells"),
        (later, 191, t + elapsed, "Twenty laps later", f"{len(later.black):,} black cells"),
    )):
        left = 28 + 500 * col
        require(col == 0 or board.heading == 0, "Expected a north-facing head")
        c.text(left, 43, title, 28, INK, 700)
        c.text(left, 81, f"Step {time:,}   ·   {span} × {span} cells", 20, SOFT)
        colors = [(INK, board.black)]
        if col == 1:
            require(target <= board.black, "A required black site is white")
            colors.append((TEAL, target))
        c.field(left, 106, 456, span, colors, board.pos, heading=board.heading)
        c.text(left + 228, 605, note, 20, TEAL if col == 1 else INK, 700, "middle")
    c.save(f"{name}-growth.svg")


if __name__ == "__main__":
    draw("narrow")
    draw("slim")
    draw("deep")
    draw("flat")
    draw("east")
