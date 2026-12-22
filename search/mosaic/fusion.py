#!/usr/bin/env python3
"""Construct the alternate donor and audit the horizontal join at y = 11."""

import argparse
import hashlib
from pathlib import Path

# Toggles relative to the exported 145-cell square. The other donor is
# already the 144-cell record. No 143-cell board enters the construction.
SOUTH_EDITS = {
    (-2, -17),
    (-2, -16),
    (-19, -12),
    (-18, -11),
    (-17, -11),
    (-20, -7),
    (-19, -7),
    (-19, -6),
    (-17, -6),
    (-21, -5),
    (-15, -5),
    (-21, -3),
    (-18, 0),
}
START = (19, 1, 0)
END = (-8, 40, 0)
CUT = 11


def require(test, message):
    if not test:
        raise ValueError(message)


def read(path, expected):
    header, *rows = path.read_text().splitlines()
    t, x, y, d, n = map(int, header.split())
    b = {tuple(map(int, row.split())) for row in rows}
    require((x, y, d) == START and (n, t) == expected, f"unexpected input {path}")
    require(len(b) == len(rows) == n, f"bad population {path}")
    return b


def save(path, t, b):
    with path.open("w") as out:
        print(t, *START, len(b), file=out)
        for p in sorted(b, key=lambda p: (p[1], p[0])):
            print(*p, file=out)


def replay(initial, time):
    """Return the full boundary word and departure words on both sides."""
    b = initial.copy()
    sides = [[], []]
    crossings = []
    x, y, d = START
    for _ in range(time):
        p = x, y
        upper = y >= CUT
        sides[upper].append((x, y, d, p in b))
        d = (d + (3 if p in b else 1)) % 4
        b.symmetric_difference_update((p,))
        x += int(d == 1) - int(d == 3)
        y += int(d == 0) - int(d == 2)
        if upper != (y >= CUT):
            crossings.append((*p, d))
    require((x, y, d) == END, "wrong terminal pose")
    return crossings, sides


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "records", type=Path, help="directory from records/check.py --export"
    )
    parser.add_argument("out", type=Path, help="directory for constructed inputs")
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    parent = read(args.records / "145.in", (145, 20586))
    north = read(args.records / "144.in", (144, 21102))
    south = parent ^ SOUTH_EDITS
    require(len(south) == 144, "wrong southern population")
    save(args.out / "alternate144.in", 20914, south)
    delta = sorted(x + 64 + 128 * (y + 64) for x, y in north ^ south)
    with (args.out / "two.arc").open("w") as out:
        print(1, 144, 20914, 0, 0, 0, len(delta), *delta, file=out)

    a, lower = replay(south, 20914)
    b, upper = replay(north, 21102)
    require(a == b and len(a) == 129, "crossing words disagree")
    low = {p for p in south if p[1] < CUT}
    high = {p for p in north if p[1] >= CUT}
    require((len(low), len(high)) == (98, 45), "wrong side populations")
    joined = low | high
    duration = len(lower[0]) + len(upper[1])
    require(duration == 21430, "wrong duration")
    word, sides = replay(joined, duration)
    require(
        word == a and sides == [lower[0], upper[1]], "hybrid departure words differ"
    )
    path = args.out / "joined143.in"
    save(path, duration, joined)
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    print(f"Matched {len(word)} crossings. Combined {len(low)} + {len(high)} marks.")
    print(f"Combined {len(lower[0])} + {len(upper[1])} = {duration} steps.")
    print(f"Text file SHA-256 {digest}")


if __name__ == "__main__":
    main()
