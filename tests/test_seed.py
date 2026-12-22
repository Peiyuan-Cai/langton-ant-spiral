"""Cross-check the publication with an independent vector implementation."""
import json
import unittest

from verify import (ROOT, Board, check, close, load_seed, muller, partner,
                    project, read_json, reference, run, target)


def trace_with_vectors(start, n):
    # Gaussian integers. A right turn multiplies by -i, a left turn by +i.
    black = {complex(*p) for p in start.black}
    p, v = complex(*start.pos), (1j, 1, -1j, -1)[start.heading]
    events = []
    for _ in range(n):
        events.append((p, v, p in black))
        v *= 1j if p in black else -1j
        black ^= {p}
        p += v

    def pair(z):
        return int(z.real), int(z.imag)
    return events, Board(frozenset(map(pair, black)), pair(p), (1j, 1, -1j, -1).index(v))


class Spiral(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.seed, cls.steps, cls.k = load_seed(ROOT / "seed.json")
        cls.report, cls.end = check(cls.seed, cls.steps, cls.k)
        cls.ref, _, cls.f0 = target(cls.k)

    def test_inputs(self):
        self.assertEqual((len(self.seed.black), self.seed.pos, self.seed.heading),
                         (173, (25, 7), 0))
        self.assertNotIn(self.seed.pos, self.seed.black)
        self.assertEqual(self.seed.grid(), (ROOT / "board.txt").read_text())
        self.assertEqual((self.steps, self.k), (26154, 3))
        self.assertEqual(self.seed.digest(),
                         "cafa88fc10afcc569a8cf367988bcc17a72d9476b0dc5071935f6ab9dfa52027")
        self.assertEqual(len(muller().black & self.seed.black), 103)

    def test_vectors_and_first_reads(self):
        a, c = trace_with_vectors(self.seed, self.steps)
        b, r = trace_with_vectors(reference(), 7848)
        self.assertEqual(c, self.end)
        self.assertEqual(r, self.ref)
        self.assertEqual((c.pos, c.heading), ((-14, 46), 0))
        self.assertEqual((len(c.black), len(r.black), len(c.black & r.black)), (2433, 1137, 1109))
        self.assertEqual(sum(x[2] for x in a), 11947)
        first = {}
        for i, (p, v, color) in enumerate(a):
            first.setdefault(p, (i, color))
        self.assertEqual(len(first), 5953)
        initial = {z: t for z, (t, black) in first.items() if black}
        self.assertEqual(set(initial), {complex(*p) for p in self.seed.black})
        self.assertEqual(max(initial.values()), 19733)
        self.assertEqual(initial[30-1j], 19733)
        short = Board(self.seed.black - {(30, -1)}, self.seed.pos, self.seed.heading)
        smaller, _ = trace_with_vectors(short, 19734)
        self.assertEqual(a[:19733], smaller[:19733])
        self.assertNotEqual(a[19733][2], smaller[19733][2])
        self.assertEqual(a[23449:], b[5143:])
        self.assertEqual(a[23448], (-17+35j, 1j, True))
        self.assertEqual(b[5142], (-17+35j, -1j, False))
        self.assertEqual(self.report["earliest_match"], (23449, 5143))

    def test_projection(self):
        self.assertEqual([partner((i, i))[0] for i in range(-3, 4)], [-1, 0, 1, -2, -1, 0, 1])
        delta = self.end.black ^ self.ref.black
        image = {project(p, self.k) for p in delta}
        guard = close(image)
        self.assertEqual((len(delta), len(image), len(guard), len(self.f0)), (1352, 1057, 1701, 1277))
        self.assertTrue(guard.isdisjoint(self.f0))
        self.assertTrue(all(partner(z) in guard for z in guard))
        # Moving back just twice would still test lap 2, which has already ended.
        self.assertEqual({z for z in delta if project(z, 2) in self.f0}, {(-17, 35)})

    def test_reject_bad_inputs(self):
        state = json.loads((ROOT / "seed.json").read_text())
        for bad in (dict(heading=True), dict(heading=4), dict(pos=[0, 0.5]),
                    dict(black=state["black"] * 2)):
            with self.assertRaises(ValueError):
                Board.parse({**state, **bad})
        with self.assertRaises(ValueError):
            read_json('{"k": 3, "k": 2}')
        with self.assertRaisesRegex(ValueError, "Pose"):
            check(self.seed, self.steps-1, self.k)
        # This far cell is still unread at the certified pose. Adding it
        # preserves the pose but puts a difference on a later spiral lap.
        late = (-48, 80)
        self.assertNotIn(late, self.seed.black)
        self.assertNotIn(late, run(self.seed, self.steps)[1])
        changed = Board(self.seed.black | {late}, self.seed.pos, self.seed.heading)
        with self.assertRaisesRegex(ValueError, "future read"):
            check(changed, self.steps, self.k)


if __name__ == "__main__":
    unittest.main()
