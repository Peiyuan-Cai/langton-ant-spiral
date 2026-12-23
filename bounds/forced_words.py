"""The exact forced reverse word after each type of last disagreement.

All letter indices and copy numbers are zero-based. Reverse words list
the *forward* turn symbols in order from the cut backwards. See FORCED.md.
"""
import argparse
import bisect
import contextlib
import csv
import io
from collections import Counter
from functools import lru_cache
from itertools import product
from pathlib import Path

from rect_examples import Examples, entrance
from rect_period import PAIRS, delta, lookup, make_trace
from release_masks import compressed
from startup import BOARD, check, undo

HEAD = "RRRLLLLRLLLLRLRL"
LOOP = "RLLRLRRL"
TAIL = "RLRLRLLLLRLLLLRRRRLRLLLLRLLLLRRRRLRLLLLRLRL"
SPECIAL = ("E", 28)
CAP = 5


def price(word):
    """Change in the minimum demand from reversing the entire forced word."""
    return word.count("L") - word.count("R") + (word[0] == "R")


def high(side, axis):
    return side in ((2, 3) if axis == 0 else (0, 3))


def margins(bounds, pair, side, key, j, m, probes, rest):
    """Sufficient half-plane conditions on the enlarged lap at index CAP."""
    for axis in (0, 1):
        if pair[axis] != CAP:
            continue
        front = high(side, axis)

        def record(label, sites, positive):
            for z in sites:
                # In an enlarged transverse dimension, also check the
                # limiting sign. On a lengthening lane check both signs.
                other = 1-axis
                alt = list(z)
                if label == "wall":
                    alt[other] = 1 if z[other] < 0 else -1
                elif pair[other] == CAP:
                    alt[other] = 1 if high(side, other) else -1
                for q in (z, alt):
                    a = delta(q, axis)
                    margin = a if positive else -1-a
                    bounds[label] = min(bounds.get(label, margin), margin)

        if key[0] in ("A", "B"):
            record("corner", probes, front)
        elif axis == side % 2:
            record("wall", probes, front)
        elif key == SPECIAL:
            record("remainder", rest, not front)
            record("head", probes[:16], not front)
            record("first loop", probes[16:24], not front)
            record("last loop", probes[8+8*m:16+8*m], front)
            record("tail", probes[16+8*m:], front)
        elif j == m-1:
            record("end", probes, not front)
        elif j == 0:
            record("first", probes, front)
        elif j == m-2:
            record("penultimate", probes, not front)


def reverse(pose, canonical, read):
    """The mismatch, every forced step and the first free probe site."""
    c = "R" if canonical == "L" else "L"
    local, word, probes = {}, [], []
    while len(word) < 1000:
        pose = undo(pose, c)
        q = pose[0]
        word.append(c)
        probes.append(q)
        local[q] = c
        q = undo(pose, "R")[0]
        after = local[q] if q in local else read(q)
        if after is None:
            return "".join(word), probes + [q]
        c = "R" if after == "L" else "L"
    raise ValueError("no free site within the finite test limit")


def verify(calc):
    tables = {p: make_trace(calc, p) for p in PAIRS}
    words, bounds = {}, {}

    @lru_cache(None)
    def later(pair, q):
        return lookup(tables, pair, q)

    for u, v in product(range(CAP+1), repeat=2):
        trace, cuts, _ = make_trace(calc, (u, v))
        suffix = {}
        after = entrance(u-7, v-7)
        count = length = single = 0

        def read(q):
            if q in suffix:
                return suffix[q]
            z, pair = compressed(q, u+1, v+1)
            return later(pair, z)

        for i in range(len(trace)-1, -1, -1):
            pose, c = trace[i]
            if read(pose[0]) is None:
                count += 1
                block = bisect.bisect_right(cuts, i)-1
                side = block//2
                a, e = cuts[2*side+1:2*side+3]
                m = (e-a)//32
                j, k = divmod(i-a, 32)
                if i < a:
                    key = ("A" if side == 3 else "B", i-cuts[block])
                else:
                    key = ("E" if j == m-1 else "V", k)
                bits, probes = reverse(after, c, read)
                length += len(bits)
                single += len(bits) == 1
                check(probes[0] == pose[0], "wrong site of disagreement")
                if key == SPECIAL:
                    check(bits == HEAD + LOOP*m + TAIL, "wrong repeated word")
                    current = after
                    for turn in HEAD:
                        current = undo(current, turn)
                    before = current
                    for turn in LOOP:
                        current = undo(current, turn)
                    a0 = trace[a][0][0]
                    a1 = trace[a+32][0][0] if a+32 < len(trace) else entrance(u-7, v-7)[0]
                    disp = tuple(x-y for x, y in zip(a0, a1))
                    check(before[1] == current[1] and
                          tuple(x-y for x, y in zip(current[0], before[0])) == disp,
                          "loop does not reverse one connector displacement")
                    check(price(bits) == 14, "wrong repeated price")
                else:
                    check(words.setdefault(key, bits) == bits, "nonuniform word")
                rest = [p[0] for p, _ in trace[i+1:e]] if key == SPECIAL else []
                margins(bounds, (u, v), side, key, j, m, probes, rest)
            suffix[pose[0]] = c
            after = pose
        check(count == 248+16*(u+v), "wrong total number of releases")
        check(length == 1507+56*(u+v), "wrong total length of all forced words")
        check(single == 155+12*(u+v), "wrong number of single-turn words")

    check(len(words) == 128, "wrong number of constant types")
    check(min(bounds.values()) >= 0, "half-plane condition failed")
    for name in ("head", "tail", "remainder"):
        check(bounds[name] >= 4, "nonunique inverse in the repeated case")
    tie = words["B", 88]
    scores = [2*price(tie[:k])+k for k in range(1, len(tie)+1)]
    check([k for k, a in enumerate(scores, 1) if a <= 0] == [2] and
          tie[:2] == "RR" and scores[1] == 0 and scores[-1] == 41,
          "wrong phase-89 startup scores")
    print("Checked 36 laps and 129 release types.")
    print("Half-plane margins", sorted(bounds.items()))
    print("Constant word length counts", sorted(Counter(map(len, words.values())).items()))
    for key in (("B", 88), ("B", 264), ("A", 324), ("V", 18)):
        w = words[key]
        print(*key, len(w), price(w), w)
    print("E 28", "59+8m", 14, f"{HEAD}({LOOP})^m{TAIL}")
    return words


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--board", type=Path, default=BOARD)
    ap.add_argument("--table", type=Path, help="output CSV for all release types")
    args = ap.parse_args()
    with contextlib.redirect_stdout(io.StringIO()):
        calc = Examples(args.board)
    words = verify(calc)
    if args.table:
        with args.table.open("w", newline="", encoding="utf-8") as f:
            out = csv.writer(f)
            out.writerow(["block", "index", "length", "price", "backward"])
            for (tag, k), w in sorted(words.items()):
                out.writerow([tag, k, len(w), price(w), w])
            out.writerow(["E", 28, "59+8m", 14, f"{HEAD}({LOOP})^m{TAIL}"])


if __name__ == "__main__":
    main()
