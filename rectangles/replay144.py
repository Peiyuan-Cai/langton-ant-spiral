"""Replay the projected donor and local search chain giving 144 marks.

Usage: python3 replay144.py 741.in v145.in [output.in]
Requires Python 3 and the accompanying replay145.py.
"""

from pathlib import Path
import sys
from replay145 import read, trace, fold

# Symmetric difference between hybrid145 and the rectangular donor at
# node 11740 of tt146.arc. The following coordinates precede contraction.
DELTA = {
    (-16, 13),
    (-15, 12),
    (-14, 17),
    (-14, 22),
    (-13, 15),
    (-13, 19),
    (-13, 21),
    (-13, 24),
    (-11, 24),
    (4, 15),
    (7, 15),
    (11, 21),
    (13, 21),
}
LOCAL = [
    ([(5, 15)], [(4, 15)]),
    ([], [(7, 14)]),
    ([(7, 14), (11, 21)], [(9, 21)]),
    ([(5, 19)], [(6, 18)]),
    ([(4, 15), (6, 18), (8, 19)], [(5, 16), (6, 20)]),
]


def main():
    target = read(sys.argv[1], (-8, 40, 0, 741))
    marks = read(sys.argv[2], (19, 1, 0, 145))
    footprint = {p for _, p, _, _ in trace(target, -8, 40, 2487)}

    def safe(changes):
        closed = set()
        for z in changes:
            while z not in closed:
                if z in footprint:
                    return False
                closed.add(z)
                z = (fold(z[0]), fold(z[1]))
        return True

    def join(seed):
        seen = set()
        for t, p, direction, grid in trace(seed, 19, 1, 26000):
            if p == (-8, 40) and not direction and safe(target ^ grid):
                print(f"marks {len(seed)}  steps {t}  unread {sorted(seed - seen)}")
                return t, seen
            seen.add(p)
        raise ValueError("No valid join within the replay limit")

    join(marks)
    marks.symmetric_difference_update({(fold(x), y) for x, y in DELTA})
    _, seen = join(marks)
    unused = marks - seen
    if unused != {(2, 15)} or not safe(unused):
        raise ValueError("The ignored site needs rechecking")
    marks.difference_update(unused)
    join(marks)
    for removed, added in LOCAL:
        if not marks.issuperset(removed) or not marks.isdisjoint(added):
            raise ValueError("Conflicting changes")
        marks.difference_update(removed)
        marks.update(added)
        t, _ = join(marks)
    if len(sys.argv) > 3:
        with Path(sys.argv[3]).open("w") as f:
            print(t, 19, 1, 0, len(marks), file=f)
            for x, y in sorted(marks, key=lambda z: z[::-1]):
                print(x, y, file=f)


if __name__ == "__main__":
    main()
