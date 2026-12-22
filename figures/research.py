"""Draw the smallest entry in records/index.json in the same frame as the release."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from records.check import history
from render import BLUE, Canvas, HAIR, INK, RED, SOFT, TEAL
from verify import ROOT, check, lap_start, load_seed, read_json, require, run

RECORDS = ROOT / "records"


def overview(seed, steps, k, end):
    n = len(seed.black)
    reference, _, _ = load_seed(ROOT / "seed.json")
    later_t = steps + lap_start(k + 20) - lap_start(k)
    later = run(seed, later_t)[0]
    c = Canvas(
        1560,
        650,
        f"A {n}-cell spiral seed",
        "Comparison against the 173-cell release, then two snapshots of the new trajectory.",
    )
    c.text(24, 42, "Changes from 173 cells", 27, INK, 700)
    c.text(24, 78, f"{n} initial marks after the edits", 21, SOFT)
    layers = [
        (INK, reference.black & seed.black),
        (RED, reference.black - seed.black),
        (TEAL, seed.black - reference.black),
    ]
    c.field(24, 102, 472, 74, layers)
    for x, (color, points), verb in zip(
        (24, 174, 361), layers, ("kept", "removed", "added")
    ):
        c.rect(x, 606, 16, 16, color)
        c.text(x + 25, 620, f"{len(points)} {verb}", 19, INK)
    for x, label, t, board, width in (
        (544, f"Comparison at lap {k}", steps, end, 108),
        (1064, "Twenty laps later", later_t, later, 188),
    ):
        require(board.heading == 0, "Expected a north-facing checkpoint")
        c.text(x, 42, label, 27, INK, 700)
        c.text(x, 78, f"Step {t:,}  ·  {len(board.black):,} black cells", 21, SOFT)
        c.field(x, 102, 472, width, [(INK, board.black)], board.pos)
        c.text(
            x + 236, 620, f"{width} × {width} cells in view", 20, SOFT, anchor="middle"
        )
    c.save("research.svg")


def grid(seed):
    n = len(seed.black)
    c = Canvas(
        980,
        1020,
        f"The initial {n}-cell board",
        "The arrow marks the head. East is right and north is up.",
    )
    arrow, direction = (("▲", "NORTH"), ("▶", "EAST"), ("▼", "SOUTH"), ("◀", "WEST"))[
        seed.heading
    ]
    c.text(86, 45, f"{n} black cells", 31, INK, 700)
    c.text(86, 83, "East is positive x. North is positive y.", 21, SOFT)
    c.text(926, 45, f"{arrow}   {seed.pos}    {direction}", 21, RED, 700, "end", 1)
    color = "black" if seed.pos in seed.black else "white"
    c.text(926, 83, f"The starting cell is {color}.", 21, SOFT, anchor="end")
    c.field(
        86, 120, 840, 75, [(INK, seed.black)], seed.pos, grid=5, heading=seed.heading
    )
    c.save("current.svg")


def path_data(index):
    board, _, _ = load_seed(ROOT / "seed.json")
    chains = {len(board.black): [(len(board.black), 26154)]}
    for row in index:
        n = row["count"]
        rows = history(row)
        chain = [(e["count"], e["steps"]) for e in map(read_json, rows)]
        chains[n] = chains[row["parent"]] + chain
    return chains[min(chains)]


def timeline(data):
    m = len(data) - 1
    rises = sum(b[0] > a[0] for a, b in zip(data, data[1:]))
    c = Canvas(
        1260,
        530,
        "How the search moved between certified boards",
        "Each point represents one verified initial board. A lower count can take more steps.",
    )
    c.text(
        32, 42, f"{data[0][0]} to {data[-1][0]} black cells in {m} edits", 29, INK, 700
    )
    c.text(
        32,
        79,
        f"The count increased on {rises} edits. The lower panel tracks the time to the comparison pose.",
        20,
        SOFT,
    )
    left, right = 139, 1188

    def xp(i):
        return left + i * (right - left) / m

    for col, title, y, h, color in (
        (0, "Initial black cells", 135, 128, TEAL),
        (1, "Steps to comparison", 331, 106, BLUE),
    ):
        nums = [pt[col] for pt in data]
        mini, maxi = min(nums), max(nums)

        def yp(v):
            return y + h * (maxi - v) / max(1, maxi - mini)

        c.text(32, y - 17, title, 18, INK, 700)
        for tick in sorted({mini, maxi, (mini + maxi) // 2}):
            c.rule(left, yp(tick), right, yp(tick), HAIR)
            c.text(left - 16, yp(tick) + 6, f"{tick:,}", 17, SOFT, anchor="end")
        path = "M" + "L".join(f"{xp(i):.2f} {yp(v):.2f}" for i, v in enumerate(nums))
        c.add(
            f'<path d="{path}" fill="none" stroke="{color}" stroke-width="3.2" stroke-linejoin="round"/>'
        )
        for i in (0, m):
            c.add(f'<circle cx="{xp(i)}" cy="{yp(nums[i])}" r="5.5" fill="{color}"/>')
    for j in sorted({round(m * i / 6) for i in range(7)}):
        c.text(xp(j), 475, str(j), 18, SOFT, anchor="middle")
    c.text((left + right) / 2, 512, "Edit number", 19, SOFT, anchor="middle")
    c.save("research-edits.svg")


if __name__ == "__main__":
    entries = read_json((RECORDS / "index.json").read_text())
    current = entries[-1]
    start, t, lap = load_seed(RECORDS / str(current["count"]) / "seed.json")
    info, finish = check(start, t, lap)
    require(start.digest() == current["sha256"], "Wrong input for plot")
    grid(start)
    overview(start, t, lap, finish)
    timeline(path_data(entries))
