"""Plot the recorded sequence of initial boards from Muller to EastSeed."""

from itertools import accumulate

from render import Canvas, HAIR, INK, SOFT, TEAL
from records.check import history
from rectangles.check import load
from rectangles.east.history import states as east_states
from rectangles.vertical import DIR, pair
from search.replay import states as first_states
from verify import ROOT, load_seed, read_json, require


def sequence():
    """Count each recorded transition once, including the new donors and joins."""
    counts = []
    boards = {}

    def mark(board, expected):
        i = len(counts) - 1
        require(counts[i] == len(board.black) == expected, "Wrong checkpoint size")
        require(counts.index(expected) == i, "Expected the first visit to this count")
        boards[i] = board

    for board, _, _ in first_states():
        counts.append(len(board.black))
        if len(counts) == 1:
            mark(board, 233)
    require(board == load_seed(ROOT / "seed.json")[0], "Wrong 173-cell board")
    mark(board, 173)

    # Work backwards from 133 to avoid the four edits on the separate 142 path.
    entries = read_json((ROOT / "records/index.json").read_text())
    records = {row["count"]: row for row in entries}
    ancestors = []
    n = 133
    while n != 173:
        row = records[n]
        require(n < row["parent"] <= 173, "Bad parent")
        ancestors.append(row)
        n = row["parent"]
    for row in reversed(ancestors):
        counts.extend(read_json(line)["count"] for line in history(row))
        require(counts[-1] == row["count"], "Wrong record endpoint")
    square, t, _ = load_seed(ROOT / "records/133/seed.json")
    mark(square, 133)

    # Each contraction first assembles a new board from two saved halves.
    def vertical(name, joined, case, size):
        counts.append(len(joined.black))
        for line in (DIR / f"{name}_reductions.txt").read_text().splitlines():
            counts.append(int(line.split()[4]))
        mark(load(case)[0], size)

    vertical("third", pair("third", t - 4592, (18, -1, 1))[0], "deep", 127)
    counts.append(129)  # Four toggles in rectangles/vertical.py before the next join.
    vertical("fourth", pair("fourth", 15381, (18, -3, 1))[0], "flat", 126)
    counts.append(127)  # Seven toggles in rectangles/east/history.py before the last join.
    for board, _ in east_states():
        counts.append(len(board.black))
    require(board == load("east")[0], "Wrong 116-cell board")
    mark(board, 116)
    require(list(boards) == [0, 290, 881, 927, 978, 1170], "Unexpected path length")
    return counts, boards


def draw(counts, boards):
    total = len(counts) - 1
    best = list(accumulate(counts, min))
    peak = counts.index(max(counts))
    blue = "#5983ad"
    c = Canvas(
        1440, 964, "From 233 to 116 initial black cells",
        f"Blue shows each board across {total:,} changes. Teal tracks the lowest count "
        "so far. Six initial boards below share the same scale and orientation.",
    )
    c.text(34, 50, "Initial black cells", 32, INK, 700)
    for x, color, title in ((866, blue, "Each board"), (1122, TEAL, "Lowest so far")):
        c.rule(x, 40, x + 48, 40, color, 5)
        c.text(x + 62, 48, title, 23, INK)

    def x(i):
        return 100 + 1240 * i / total

    def y(n):
        return 500 - (n - 116) * 2.62

    for n in range(120, 271, 30):
        c.rule(x(0), y(n), x(total), y(n), HAIR)
        c.text(72, y(n) + 7, str(n), 21, SOFT, anchor="end")
    for i in [*range(0, 1100, 200), total]:
        c.text(x(i), 566, f"{i:,}", 21, SOFT, anchor="middle")
    c.text(730, 605, "Change number", 22, SOFT, anchor="middle")

    def curve(values, color, width, stepped=False):
        d = [f"M{x(0)} {y(values[0]):.2f}"]
        for i, n in enumerate(values[1:], 1):
            if stepped:
                if n != values[i - 1]:
                    d.append(f"H{x(i):.2f}V{y(n):.2f}")
            else:
                d.append(f"L{x(i):.2f} {y(n):.2f}")
        c.add(f'<path d="{"".join(d)}" fill="none" stroke="{color}" '
              f'stroke-width="{width}" stroke-linejoin="round" stroke-linecap="round"/>')

    curve(counts, blue, 3)
    curve(best, TEAL, 4, stepped=True)
    for i in boards:
        px, py = x(i), y(counts[i])
        n = counts[i]
        # Separate the three labels around the last two vertical contractions.
        dx = {133: -24, 126: 24}.get(n, 0)
        baseline = 528 if n in (133, 127, 126) else py + 35
        if i == 0:
            dx, baseline = 16, py - 21
        if n in (133, 127, 126):
            c.rule(px, py, px + dx, baseline - 23, TEAL, 1.6)
        c.add(f'<circle cx="{px}" cy="{py}" r="7" fill="{TEAL}" stroke="white" stroke-width="2"/>')
        c.text(px + dx, baseline, str(n), 23, INK, 700, "middle")
    c.text(x(peak) - 16, y(counts[peak]) + 10, f"{counts[peak]} after shortening the horizontal sides",
           21, INK, 700, "end")
    c.rule(34, 629, 1406, 629)
    for col, (i, seed) in enumerate(boards.items()):
        left = 34 + col * 233
        c.text(left + 103, 670, f"{len(seed.black)} cells", 24, INK, 700, "middle")
        c.field(left, 690, 207, 71, [(INK, seed.black)], seed.pos, heading=seed.heading)
        c.text(left + 103, 934, f"Change {i:,}" if i else "Muller’s start",
               21, SOFT, anchor="middle")
    c.save("reductions.svg")


if __name__ == "__main__":
    draw(*sequence())
