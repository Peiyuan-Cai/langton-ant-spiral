"""Cross-check the record boards and the literals submitted to Lean."""
import ast
import re
import unittest

from test_seed import trace_with_vectors
from verify import ROOT, Board, check, close, load_seed, project, read_json, reference, run

RECORDS = ROOT / "records"
LEAN = ROOT / "lean" / "RecordSeed"


class Research(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.index = read_json((RECORDS / "index.json").read_text())
        cls.current = cls.index[-1]["count"]
        cls.seed, cls.t, cls.k = load_seed(RECORDS / str(cls.current) / "seed.json")

    def test_record_grids_and_turns(self):
        prior = {173}
        for row in self.index:
            n = row["count"]
            with self.subTest(n=n):
                self.assertIn(row["parent"], prior)
                self.assertLess(n, min(prior))
                prior.add(n)
                folder = RECORDS / str(n)
                b, t, k = load_seed(folder / "seed.json")
                self.assertEqual(b.digest(), row["sha256"])
                self.assertEqual(len(b.black), n)
                self.assertEqual(b.grid().encode(), (folder / "board.txt").read_bytes())
                proof, end = check(b, t, k)
                self.assertEqual(proof["hits"], 0)
                tr, actual = trace_with_vectors(b, t)
                self.assertEqual(actual, end)
                first = {}
                for i, (z, _, black) in enumerate(tr):
                    if z not in first:
                        first[z] = i, black
                marks = {z: i for z, (i, black) in first.items() if black}
                self.assertEqual(set(marks), {complex(*p) for p in b.black})
                self.assertEqual(max(marks.values()) + 1, proof["all_read_by"])
                ref, _ = trace_with_vectors(reference(), proof["reference_steps"])
                r, s = proof["earliest_match"]
                self.assertEqual(tr[r:], ref[s:])
                if r and s:
                    self.assertNotEqual(tr[r-1][2], ref[s-1][2])

    def test_replay_and_masks(self):
        source = (LEAN / "Input.lean").read_text()
        literal = source.split("input := ", 1)[1].split("  start :=", 1)[0]
        self.assertEqual(ast.literal_eval(literal), sorted(self.seed.black))
        self.assertIn(f"start := ⟨{self.seed.pos}, {self.seed.heading}⟩", source)
        self.assertIn(f"delay := {self.t}\n", source)
        self.assertIn(f"lapNo := {self.k}\n", source)
        self.assertIn("sha256:" + self.seed.digest(), source)
        proofs = "\n".join(p.read_text() for p in LEAN.glob("Replay*.lean"))
        meta, end = check(self.seed, self.t, self.k)

        def mask(name):
            bits = int(re.search(rf"\b{name}(?: : Nat)? := (0x[a-fA-F0-9]+)\n", source)[1], 16)
            return {(i % 129 - 64, i // 129 - 64)
                    for i in range(bits.bit_length()) if (bits >> i) & 1}

        def inspect(name, start, length, pending):
            runs = sorted((int(i), int(n)) for i, n in
                          re.findall(rf"theorem {name}(\d+) : drive (\d+)", proofs))
            self.assertEqual(sum(n for i, n in runs), length)
            b = start
            for j, (i, n) in enumerate(runs):
                self.assertEqual(j, i)
                b, sites, _ = run(b, n)
                pending = pending.difference(sites)
                if i+1 != len(runs):
                    self.assertEqual(mask(f"{name}{i}Board"), b.black)
                    self.assertEqual(mask(f"{name}{i}Pending"), pending)
            self.assertFalse(pending)
            return b

        self.assertEqual(mask("before"), self.seed.black)
        self.assertEqual(inspect("ant", self.seed, self.t, self.seed.black), end)
        ref = inspect("ref", reference(), meta["reference_steps"], set())
        self.assertEqual((ref.pos, ref.heading), (end.pos, end.heading))
        self.assertEqual(mask("after"), end.black)
        self.assertEqual(mask("refEnd"), ref.black)
        self.assertFalse(mask("unread"))
        diff = end.black ^ ref.black
        self.assertEqual(mask("defects"), diff)
        self.assertEqual(mask("guard"), close(project(p, self.k) for p in diff))
        theorem = (LEAN / "Verified.lean").read_text()
        self.assertIn(f"candidate.board.card = {self.current}", theorem)
        self.assertIn(f"∀ j < {meta['all_read_by']},", theorem)
        grid = (LEAN.parent / "RecordGrid.lean").read_text()
        self.assertIn(f'include_str "../records/{self.current}/board.txt"', grid)

    def test_reject_damaged_record(self):
        b = self.seed
        _, visits, _ = run(b, self.t)
        first = {}
        for i, p in enumerate(visits):
            first.setdefault(p, i)
        last = max(b.black, key=first.get)
        damaged = Board(b.black - {last}, b.pos, b.heading)
        with self.assertRaises(ValueError):
            check(damaged, self.t, self.k)
        with self.assertRaises(ValueError):
            check(b, self.t - 1, self.k)


if __name__ == "__main__":
    unittest.main()
