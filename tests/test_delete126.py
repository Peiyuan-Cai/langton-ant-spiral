"""Check the input, the prescribed highway and the last witnesses."""

import json
from math import comb
import re
import unittest

from bounds.delete126 import verify_witnesses as audit
from rectangles.check import load
from verify import ROOT


class Deletions(unittest.TestCase):
    def test_start_and_word(self):
        ant, t, x, y = load("flat")
        self.assertEqual((t, x, y), (23405, 2, 0))
        self.assertEqual((ant.pos, ant.heading), ((18, -3), 1))
        self.assertEqual(frozenset(audit.load()), ant.black)
        self.assertEqual(
            (audit.HERE / "ce126.in").read_bytes(),
            (ROOT / "bounds/segment126/ce126.in").read_bytes(),
        )
        challenge = (ROOT / "lean/Challenge.lean").read_text()
        expected = re.search(r'def w : List Char :=\s*"([RL]{104})"', challenge)[1]
        self.assertEqual(audit.STANDARD.decode("ascii"), expected)
        source = (audit.HERE / "check_delete.cpp").read_text()
        literal = source.split("constexpr char standard[] = ", 1)[1].split(";", 1)[0]
        self.assertEqual("".join(re.findall(r'"([RL]+)"', literal)), expected)

    def test_latest_certificates(self):
        cells = audit.load()
        stats = json.loads((audit.HERE / "results.json").read_text())
        ends = [
            (61360, -8, 45, 1, -2, 2),
            (91416, -4, -55, 1, -2, -2),
            (249184, 72, -35, 1, 2, -2),
        ]
        self.assertEqual(len(stats), len(ends))
        for k, (row, witness) in enumerate(zip(stats, ends), 1):
            with self.subTest(k=k):
                self.assertEqual(row["deleted"], k)
                self.assertEqual(row["cases"], comb(126, k))
                self.assertEqual(sum(row["SW_NW_SE_NE"]), row["cases"])
                self.assertEqual(row["unresolved"], 0)
                self.assertEqual(row["latest_start"], witness[0])
                self.assertEqual(len(set(row["indices"])), k)
                audit.verify(cells, row["indices"], witness)
                with self.assertRaises(ValueError):
                    audit.verify(cells, row["indices"], (*witness[:-1], -witness[-1]))


if __name__ == "__main__":
    unittest.main()
