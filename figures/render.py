#!/usr/bin/env python3
"""Generate the vector figures directly from the certified initial state."""
from html import escape
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from verify import ROOT, check, close, lap_start, load_seed, muller, project, require, run, target

INK = "#112437"
BLUE = "#144d75"
TEAL = "#007d71"
RED = "#d34321"
SOFT = "#52687a"
HAIR = "#d1dce2"
FIELD = "#f6f9fa"
FONT = "DejaVu Sans, Arial, sans-serif"


class Canvas:
    def __init__(self, width, height, title, desc):
        self.content = [
            f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" '
            f'viewBox="0 0 {width} {height}" role="img">',
            f"<title>{escape(title)}</title><desc>{escape(desc)}</desc>",
            '<rect width="100%" height="100%" fill="white"/>',
        ]

    def add(self, s):
        self.content.append(s)

    def text(self, x, y, s, size=20, color=INK, weight=400, anchor="start", spacing=0):
        self.add(f'<text x="{x}" y="{y}" font-family="{FONT}" font-size="{size}" '
                 f'font-weight="{weight}" fill="{color}" text-anchor="{anchor}" '
                 f'letter-spacing="{spacing}">{escape(s)}</text>')

    def rect(self, x, y, w, h, c, outline="none"):
        self.add(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" fill="{c}" stroke="{outline}"/>')

    def rule(self, x, y, u, v, color=HAIR, width=1):
        self.add(f'<path d="M{x} {y}L{u} {v}" fill="none" stroke="{color}" stroke-width="{width}"/>')

    def field(self, x, y, side, span, layers, ant=None, center=(0, 3), grid=0, heading=0):
        """Pixel (x,y) is the upper left corner. Grid coordinates label cell centers."""
        self.rect(x, y, side, side, FIELD, HAIR)
        if span % 2 == 0:
            center = (center[0]+.5, center[1]+.5)
        scale = side/span
        x0, y0 = x+side/2-center[0]*scale, y+side/2+center[1]*scale
        if grid:
            for n in range(-span, span+1):
                a, b = x0+n*scale, y0-n*scale
                weight = 1.5 if n % grid == 0 else 0.5
                line = "#c1d0d8" if n % grid == 0 else "#e0e7eb"
                if x < a < x+side:
                    self.rule(a, y, a, y+side, line, weight)
                    if n % grid == 0:
                        self.text(a, y+side+28, str(n), 18, SOFT, anchor="middle")
                if y < b < y+side:
                    self.rule(x, b, x+side, b, line, weight)
                    if n % grid == 0:
                        self.text(x-13, b+6, str(n), 18, SOFT, anchor="end")
        self.add(f'<g transform="translate({x0} {y0}) scale({scale} {-scale})">')
        for color, points in layers:
            require(all(abs(i-center[0])+.5 <= span/2 and abs(j-center[1])+.5 <= span/2
                        for i, j in points), "A plotted cell would be cut off")
            # A subpath per filled run keeps the SVG small and preserves exact geometry.
            lines, prev = [], None
            for j, i in sorted((j, i) for i, j in points):
                if prev != (j, i-1):
                    lines.append([i, j, 1])
                else:
                    lines[-1][2] += 1
                prev = j, i
            commands = "".join(f"M{i-.5} {j-.5}h{w}v1h-{w}z" for i, j, w in lines)
            self.add(f'<path d="{commands}" fill="{color}"/>')
        self.add('</g>')
        if ant is not None:
            a, b = x0+ant[0]*scale, y0-ant[1]*scale
            size = max(6, scale*.65)
            require(heading in range(4), "Invalid arrow heading")
            rotation = f" rotate({90*heading})" if heading else ""
            self.add(f'<g transform="translate({a} {b}) scale({size}){rotation}">'
                     f'<path d="M0 -1.8L1 1L0 .52L-1 1Z" fill="{RED}" stroke="white" '
                     'stroke-width=".23" stroke-linejoin="round"/></g>')

    def save(self, name):
        (HERE / name).write_text("\n".join(self.content + ["</svg>", ""]), encoding="utf-8")


def growth(seed, time, k, end):
    title = "From a finite seed to an expanding square spiral"
    c = Canvas(1560, 638, title, "Three snapshots at different spatial scales. Orange arrows mark the ant.")
    later_time = time + lap_start(k+20) - lap_start(k)
    later = run(seed, later_time)[0]
    values = [(0, seed, 74, "Initial board"), (time, end, 108, "Certified join"),
              (later_time, later, 188, "Twenty laps later")]
    for i, (steps, board, span, label) in enumerate(values):
        x = 24 + i*520
        c.text(x, 38, label, 28, INK, 700)
        c.text(x, 72, f"Step {steps:,}  ·  {len(board.black):,} black cells", 22, SOFT)
        require(board.heading == 0, "Only north-facing poses are drawn")
        c.field(x, 94, 472, span, [(INK, board.black)], board.pos)
        c.text(x+236, 603, f"{span} × {span} cells in view", 20, SOFT, anchor="middle")
    c.save("growth.svg")


def seed_plot(seed):
    c = Canvas(980, 1020, "The initial 173-cell board",
               "The ant is on a white cell at (25,7), facing north. East is right.")
    c.text(86, 45, f"{len(seed.black)} black cells", 31, INK, 700)
    c.text(86, 83, "East is positive x. North is positive y.", 21, SOFT)
    c.text(926, 45, "▲   (25, 7)    NORTH", 21, RED, 700, "end", 1)
    c.text(926, 83, "The starting cell is white.", 21, SOFT, anchor="end")
    c.field(86, 120, 840, 75, [(INK, seed.black)], seed.pos, grid=5)
    c.save("seed.svg")


def certificate(end, k):
    goal, _, footprint = target(k)
    difference = end.black ^ goal.black
    guard = close(project(z, k) for z in difference)
    require(guard.isdisjoint(footprint), "Guard hits the first footprint")
    c = Canvas(1240, 764, "Why the two boards agree forever",
               "Orange shows different colours at the join. The teal closure avoids all blue reads.")
    for x, title, desc in ((24, "At the join", "The head poses agree."),
                           (644, "After projection and closure", "The two sets are disjoint.")):
        c.text(x, 40, title, 26, INK, 700)
        c.text(x, 75, desc, 21, SOFT)
    c.field(24, 100, 572, 108, [(INK, end.black & goal.black), (RED, difference)])
    c.field(644, 100, 572, 108, [(BLUE, footprint), (TEAL, guard)])
    for x, y, color, text in (
            (24, 708, INK, f"{len(end.black & goal.black):,} black on both boards"),
            (24, 741, RED, f"{len(difference):,} different colours"),
            (644, 708, BLUE, f"{len(footprint):,} distinct sites read in lap 0"),
            (644, 741, TEAL, f"{len(guard):,} sites in the closed set")):
        c.rect(x, y-15, 17, 17, color)
        c.text(x+30, y, text, 20, INK)
    c.save("certificate.svg")


def edits(seed):
    start = muller()
    counts = [len(start.black)] + [json.loads(line)["count"] for line in
                                  (ROOT / "search/history.jsonl").read_text().splitlines()]
    c = Canvas(1420, 654, "Changing the seed",
               "Initial cells kept, removed or added relative to Muller, and the complete population history.")
    c.text(25, 42, "Which cells changed?", 26, INK, 700)
    c.text(25, 78, "Relative to Muller’s 233-cell board", 21, SOFT)
    groups = [(INK, start.black & seed.black), (RED, start.black - seed.black),
              (TEAL, seed.black - start.black)]
    c.field(25, 103, 474, 74, groups)
    for x, word, (color, points) in zip((25, 166, 349), ("kept", "removed", "added"), groups):
        c.rect(x, 599, 16, 16, color)
        c.text(x+24, 613, f"{len(points)} {word}", 19, INK)
    c.text(566, 42, "The verified sequence of edits", 26, INK, 700)
    ups = sum(a < b for a,b in zip(counts, counts[1:]))
    c.text(566, 78, f"{ups} of {len(counts)-1} changes temporarily increased the population.", 21, SOFT)
    def xp(i):
        return 629 + i/(len(counts)-1)*722
    def yp(n):
        return 128 + (235-n)*6.30
    for n in (180, 190, 200, 210, 220, 230):
        c.rule(629, yp(n), 1351, yp(n))
        c.text(611, yp(n)+7, str(n), 18, SOFT, anchor="end")
    for i in (0, 50, 100, 150, 200, 250, len(counts)-1):
        c.text(xp(i), 574, str(i), 18, SOFT, anchor="middle")
    c.text(990, 614, "Edit number", 20, SOFT, anchor="middle")
    curve = "M" + "L".join(f"{xp(i):.2f} {yp(n):.2f}" for i,n in enumerate(counts))
    c.add(f'<path d="{curve}" fill="none" stroke="{TEAL}" stroke-width="3.3" stroke-linejoin="round"/>')
    for i in (0, 197, len(counts)-1):
        x, y = xp(i), yp(counts[i])
        c.add(f'<circle cx="{x}" cy="{y}" r="6" fill="{INK}"/>')
        c.text(x+7, y-14, str(counts[i]), 19, INK, 700)
    c.save("edits.svg")


if __name__ == "__main__":
    board, delay, lap = load_seed(ROOT / "seed.json")
    _, joined = check(board, delay, lap)
    growth(board, delay, lap, joined)
    seed_plot(board)
    certificate(joined, lap)
    edits(board)
