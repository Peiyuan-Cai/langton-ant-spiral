"""Show the last twelve edits that turned the 117-mark start into 116."""

from render import Canvas, HAIR, INK, RED, SOFT, TEAL
from rectangles.east.history import states
from rectangles.check import load
from verify import require, run


def draw():
    path = list(states())
    initial, _ = path[178]
    final, t = path[190]
    require(load("east") == (final, t + 8928, 1, 0), "Wrong last board")
    after, _, bits = run(path[189][0], 5)
    require(after == path[188][0] and bits == bytes([0, 0, 0, 0, 1]), "Wrong launch")

    c = Canvas(
        1440, 640, "From 117 to 116 initial black cells",
        "The two boards share 106 marks. The last twelve edits reach 121 marks "
        "before two changes of starting pose and a final deletion give 116.",
    )
    c.text(24, 43, "Changes from 117 to 116", 28, INK, 700)
    c.text(24, 80, "Both boards use the same coordinates.", 21, SOFT)
    layers = [
        (INK, initial.black & final.black),
        (RED, initial.black - final.black),
        (TEAL, final.black - initial.black),
    ]
    c.field(24, 105, 468, 45, layers)
    for x, (color, points), label in zip(
        (24, 180, 365), layers, ("kept", "removed", "added"), strict=True
    ):
        c.rect(x, 601, 16, 16, color)
        c.text(x + 25, 616, f"{len(points)} {label}", 19)

    c.text(556, 43, "Black cells after each edit", 28, INK, 700)
    c.text(556, 80, "Each point is an initial board that reaches the same spiral.", 21, SOFT)

    def x(i):
        return 628 + 62 * (i - 178)

    def y(n):
        return 395 - 49 * (n - 116)

    for n in range(116, 122):
        c.text(602, y(n) + 6, str(n), 19, SOFT, anchor="end")
        c.rule(618, y(n), 1382, y(n), HAIR)
    for i in range(178, 191):
        count = len(path[i][0].black)
        color = TEAL if i >= 189 else INK
        if i > 178:
            c.rule(x(i - 1), y(len(path[i - 1][0].black)), x(i), y(count), color, 4)
        c.text(x(i), 435, str(i), 18, SOFT, anchor="middle")
    for i in range(178, 191):
        count = len(path[i][0].black)
        color = TEAL if i >= 189 else INK
        c.add(f'<circle cx="{x(i)}" cy="{y(count)}" r="7" fill="{color}" stroke="white" stroke-width="2"/>')
    c.text(1000, 470, "Edit number", 19, SOFT, anchor="middle")
    c.rule(556, 495, 1408, 495)
    for row, (idx, note) in enumerate((
        ("189", "Five extra turns restore the previous state and save three marks."),
        ("190", "Removing (11, −7) adds four turns and saves one more mark."),
    )):
        baseline = 548 + 53 * row
        c.text(556, baseline, idx, 22, TEAL, 700)
        c.text(628, baseline, note, 21)
    c.save("east-edits.svg")


if __name__ == "__main__":
    draw()
