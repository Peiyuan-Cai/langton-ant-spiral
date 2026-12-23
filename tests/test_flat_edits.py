"""Independent checks for neighborhood searches around the flat example."""

from hashlib import sha256
import json
import sys
import unittest

from rectangles.check import certify, load
from verify import Board, ROOT, STEP

sys.path.insert(0, str(ROOT / "bounds"))
from flat_family import BASIS, apply, highway


class FlatEdits(unittest.TestCase):
    def test_input_hashes(self):
        data = json.loads((ROOT / "bounds/prefix126/results.json").read_text())
        for label, name in (
            ("reference", "sources/gundersen741.txt"),
            ("seed", "bounds/segment126/ce126.in"),
        ):
            self.assertEqual(
                sha256((ROOT / name).read_bytes()).hexdigest(), data[label + "_sha256"]
            )

    def test_population_and_delays(self):
        seed, t, x, y = load("flat")
        starts = set()
        good = {}
        for mask in range(1 << len(BASIS)):
            pts, delay = apply(set(seed.black), mask)
            starts.add(frozenset(pts))
            a = bool(mask & 1) and not mask & 64
            b = bool(mask & 8) and not mask & 16
            self.assertEqual(len(pts), 130 if a else 126)
            if not (a or b):
                good[mask] = delay
        self.assertEqual((len(starts), len(good)), (256, 144))
        self.assertEqual((min(good.values()), max(good.values())), (14093, 14481))
        for m in (min(good, key=good.get), max(good, key=good.get), 255):
            ink, delay = apply(set(seed.black), m)
            board = Board(frozenset(ink), seed.pos, seed.heading)
            certify(board, t + delay - good[0], x, y)

    def test_remote_highway_obstacle(self):
        ink = set()
        p, d = (0, 0), 0
        block = []
        for t in range(10088 + 104):
            if t >= 10088:
                block.append((p, d))
            d = (d + (3 if p in ink else 1)) % 4
            ink.symmetric_difference_update({p})
            a, b = STEP[d]
            p = p[0] + a, p[1] + b
        self.assertTrue(highway(ink, block, (p, d)))
        (x, y), _ = block[0]
        dx, dy = p[0] - x, p[1] - y
        for k, ok in ((10**6, False), (-(10**6), True)):
            obstacle = (x + k * dx, y + k * dy)
            self.assertEqual(highway(ink | {obstacle}, block, (p, d)), ok)


if __name__ == "__main__":
    unittest.main()
