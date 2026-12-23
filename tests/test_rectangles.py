"""Independent vector walks and comparisons with the Lean inputs."""

import ast
import re
import unittest

from rectangles.check import certify, compare, load
from test_seed import trace_with_vectors
from verify import ROOT, Board, reference

CASES = (
    ("east", 116, 22401, 1, 0, 9300, 1238, 1197, 1551),
    ("flat", 126, 23405, 2, 0, 9390, 1296, 1193, 1504),
    ("deep", 127, 22269, 1, 0, 9994, 1269, 1220, 1676),
    ("slim", 134, 23044, 0, 2, 12695, 1337, 1263, 1778),
    ("narrow", 137, 21040, 0, 1, 12813, 1268, 1242, 1901),
    ("wide", 145, 24218, 1, 0, 18210, 1436, 1384, 2077),
    ("tall", 159, 24198, 1, 2, 17942, 1478, 1336, 2026),
)


def lift(a, count):
    if -2 <= a < 2:
        return range(a - 2 * count, a + 2 * count + 1, 4)
    return [a + (2 if a >= 2 else -2) * count]


def shifted(vertices, x, y):
    return {(p, q) for a, b in vertices for p in lift(a, x) for q in lift(b, y)}


def mask(text, key):
    value = int(re.search(rf"\b{key} := (0x[a-fA-F0-9]+)", text)[1], 16)
    return {
        (i % 129 - 64, i // 129 - 64)
        for i in range(value.bit_length())
        if (value >> i) & 1
    }


class Rectangles(unittest.TestCase):
    def test_inputs_and_guard(self):
        base = reference()
        for case, count, delay, x, y, last, nd, np, nc in CASES:
            with self.subTest(case=case):
                initial, t, width, height = load(case)
                self.assertEqual(
                    (len(initial.black), t, width, height), (count, delay, x, y)
                )
                self.assertNotIn(initial.pos, initial.black)
                end, expected, diff, projected, guard, all_read = certify(
                    initial, t, x, y
                )
                self.assertEqual(
                    (all_read, len(diff), len(projected), len(guard)),
                    (last, nd, np, nc),
                )
                self.assertEqual(expected, shifted(base.black, x, y))
                trace, final = trace_with_vectors(initial, t)
                self.assertEqual(end, final)
                first = {}
                for i, (point, _, black) in enumerate(trace):
                    first.setdefault(point, (i + 1, black))
                marks = {z: i for z, (i, black) in first.items() if black}
                self.assertEqual(set(marks), {complex(*p) for p in initial.black})
                self.assertEqual(max(marks.values()), last)
                source = (
                    ROOT / "lean" / f"{case.title()}Seed" / "Input.lean"
                ).read_text()
                literal = source.split("input := ", 1)[1].split("  start :=", 1)[0]
                self.assertEqual(ast.literal_eval(literal), sorted(initial.black))
                self.assertIn(f"start := ⟨{initial.pos}, {initial.heading}⟩", source)
                self.assertIn(f"delay := {delay}\n", source)
                self.assertIn(f"lapNo := {y}\n", source)
                self.assertIn("sha256:" + initial.digest(), source)
                for key, sites in (
                    ("before", initial.black),
                    ("after", end.black),
                    ("refEnd", expected),
                    ("defects", diff),
                    ("guard", guard),
                ):
                    self.assertEqual(mask(source, key), sites)
                self.assertIn("unread := 0", source)
                compare(end, x, y, 3)

    def test_independent_words_and_markers(self):
        base, _ = trace_with_vectors(reference(), 2488)

        def word(events):
            return "".join("L" if read else "R" for _, _, read in events)

        moves = word(base)
        b, v, a = moves[:303], moves[303:335], moves[-651:-288]
        self.assertEqual((len(a), len(b), len(v)), (363, 303, 32))
        self.assertEqual((a[235], b[235], v[15], b[15]), ("L", "R", "L", "R"))
        marker = "RRRLRLLLLRRRRLRRR"
        for p, q in [(a, v), (b, v), (v, v), (v, b), (v, a)]:
            hits = [i for i in range(len(p)) if (p + q).startswith(marker, i)]
            self.assertEqual(hits, [] if p == v else [0])
        footprint = {(int(z.real), int(z.imag)) for z, _, _ in base}
        for case, *_ in CASES:
            with self.subTest(case=case):
                initial, t, x, y = load(case)
                _, state = trace_with_vectors(initial, t)
                for _ in range(6):
                    visits, state = trace_with_vectors(state, 2488 + 64 * (x + y))
                    self.assertEqual(
                        word(visits),
                        b
                        + v * (11 + y)
                        + b
                        + v * (9 + x)
                        + b
                        + v * (9 + y)
                        + a
                        + v * (9 + x),
                    )
                    self.assertEqual(
                        {(int(z.real), int(z.imag)) for z, _, _ in visits},
                        shifted(footprint, x, y),
                    )
                    x, y = x + 1, y + 1
                    self.assertEqual(
                        (state.pos, state.heading), ((-8 - 2 * x, 40 + 2 * y), 0)
                    )

    def test_text_grid_relative_to_ant(self):
        for case, *_ in CASES:
            with self.subTest(case=case):
                seed, _, _, _ = load(case)
                path = ROOT / "rectangles" / case / "board.txt"
                header, *rows = path.read_text().splitlines()
                r, c, d = map(int, header.split())
                self.assertEqual(d, seed.heading)
                self.assertEqual(rows[r][c], ".")
                self.assertEqual(len({len(row) for row in rows}), 1)
                self.assertEqual(set("".join(rows)), {"X", "."})
                ax, ay = seed.pos
                marks = {
                    (ax + x - c, ay + r - y)
                    for y, row in enumerate(rows)
                    for x, symbol in enumerate(row)
                    if symbol == "X"
                }
                self.assertEqual(marks, seed.black)

    def test_negative_controls(self):
        for case, *_ in CASES:
            with self.subTest(case=case):
                seed, t, x, y = load(case)
                with self.assertRaises(ValueError):
                    certify(seed, t - 1, x, y)
                wrong = Board(seed.black, seed.pos, (seed.heading + 1) % 4)
                with self.assertRaises(ValueError):
                    certify(wrong, t, x, y)
                with self.assertRaises(ValueError):
                    certify(seed, t, y, x)
                trace, _ = trace_with_vectors(seed, t)
                seen = {point for point, _, _ in trace}
                # Insert a mark at a site read during a future lap but
                # never touched in the original finite startup.
                p = (-8 - 2 * x, 40 + 2 * y)
                self.assertNotIn(complex(*p), seen)
                damaged = Board(seed.black ^ {p}, seed.pos, seed.heading)
                with self.assertRaisesRegex(ValueError, "future read"):
                    certify(damaged, t, x, y, require_reads=False)


if __name__ == "__main__":
    unittest.main()
