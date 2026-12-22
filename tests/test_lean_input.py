"""Read the literals back from Lean, without importing the input generator."""
import ast
import re
import unittest

from verify import ROOT, close, load_seed, project, reference, run

LEAN = ROOT / "lean"


class LeanInput(unittest.TestCase):
    def test_literal_grid_and_checkpoints(self):
        grid = (LEAN / "Corner/Grid.lean").read_text(encoding="utf8")
        self.assertEqual(re.findall(r'"([.X]{78})"', grid),
                         (ROOT / "sources/gundersen741.txt").read_text().splitlines())
        source = (LEAN / "SmallSeed/Input.lean").read_text(encoding="utf8")
        seed, steps, k = load_seed(ROOT / "seed.json")
        literal = source.split("input := ", 1)[1].split("  start :=", 1)[0]
        self.assertEqual(ast.literal_eval(literal), sorted(seed.black))
        self.assertIn(f"start := ⟨{seed.pos}, {seed.heading}⟩", source)
        self.assertIn(f"delay := {steps}\n", source)
        self.assertIn(f"lapNo := {k}\n", source)

        def unpack(name):
            match = re.search(rf"\b{name}(?: : Nat)? := (0x[0-9a-fA-F]+)\n", source)
            self.assertIsNotNone(match, name)
            bits = int(match[1], 16)
            return {(i % 129 - 64, i // 129 - 64)
                    for i in range(bits.bit_length()) if (bits >> i) & 1}

        self.assertEqual(unpack("before"), seed.black)
        for i, t in enumerate([4096, 8192, 12288, 16384, 19734, 20480, 24576]):
            state, sites, _ = run(seed, t)
            self.assertEqual(unpack(f"ant{i}Board"), state.black)
            self.assertEqual(unpack(f"ant{i}Pending"), seed.black.difference(sites))
        self.assertEqual(unpack("ref0Board"), run(reference(), 4096)[0].black)
        self.assertEqual(unpack("ref0Pending"), set())
        final, sites, _ = run(seed, steps)
        other, _, _ = run(reference(), 7848)
        self.assertEqual(unpack("after"), final.black)
        self.assertEqual(unpack("unread"), seed.black.difference(sites))
        self.assertEqual(unpack("refEnd"), other.black)
        diff = final.black ^ other.black
        self.assertEqual(unpack("defects"), diff)
        self.assertEqual(unpack("guard"), close(project(p, k) for p in diff))


if __name__ == "__main__":
    unittest.main()
