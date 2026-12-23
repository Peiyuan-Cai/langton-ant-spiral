"""Certify a join into a rectangular spiral, then test the exact words of later laps."""

import argparse
from functools import lru_cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify import (
    ROOT,
    Board,
    close,
    natural,
    read_json,
    reference,
    require,
    run,
    target,
)

DIR = ROOT / "rectangles"


def shrink(x):
    return x + 2 if x < 0 else x - 2


def pull(x, n):
    for _ in range(n):
        x = shrink(x)
    return x


def back(p, x, y):
    return pull(p[0], x), pull(p[1], y)


@lru_cache(None)
def spread(x, n):
    if not n:
        return (x,)
    return tuple(z for y in spread(x, n - 1) for z in (y - 2, y + 2) if shrink(z) == y)


def expand(cells, x, y):
    return {(u, v) for a, b in cells for u in spread(a, x) for v in spread(b, y)}


def pose(x, y):
    return (-8 - 2 * x, 40 + 2 * y), 0


def load(name):
    data = read_json((DIR / name / "seed.json").read_text())
    b = Board.parse(data)
    require(
        b.grid().encode() == (DIR / name / "board.txt").read_bytes(),
        "Text grid differs",
    )
    return b, natural(data["steps"]), natural(data["x"]), natural(data["y"])


def certify(b, delay, x, y, *, require_reads=True):
    end, sites, _ = run(b, delay)
    require((end.pos, end.heading) == pose(x, y), "Wrong comparison pose")
    expected = expand(reference().black, x, y)
    require(len(expected) == 741 + 16 * (x + y), "Unexpected preimage size")
    diff = end.black ^ expected
    image = {back(p, x, y) for p in diff}
    guard = close(image)
    _, _, footprint = target(0)
    require(guard.isdisjoint(footprint), "A difference lies on a future read site")
    first = {}
    for t, z in enumerate(sites, 1):
        first.setdefault(z, t)
    if require_reads:
        require(b.black <= first.keys(), "An initial black cell remains unread")
    last = max(first[z] for z in b.black) if b.black <= first.keys() else None
    return end, expected, diff, image, guard, last


def compare(end, x, y, laps):
    """Diagnostic only. The projection proof already handles infinitely many laps."""
    _, _, base = run(reference(), 2488)
    _, _, footprint = target(0)
    b, v, a = base[:303], base[303:335], base[-651:-288]
    require(
        base == b + v * 11 + b + v * 9 + b + v * 9 + a + v * 9, "Block decomposition"
    )
    for i in range(laps):
        word = (
            b
            + v * (11 + y + i)
            + b
            + v * (9 + x + i)
            + b
            + v * (9 + y + i)
            + a
            + v * (9 + x + i)
        )
        end, sites, actual = run(end, len(word))
        require(actual == word, f"Turn mismatch on lap {i}")
        require(
            set(sites) == expand(footprint, x + i, y + i), f"Wrong footprint on lap {i}"
        )
        require(
            (end.pos, end.heading) == pose(x + i + 1, y + i + 1),
            f"Wrong exit on lap {i}",
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--laps", type=int, default=10)
    args = parser.parse_args()
    for name in ("tall", "wide", "narrow", "slim", "deep", "flat", "east"):
        verify(name, natural(args.laps))


def verify(name, laps):
    seed, delay, x, y = load(name)
    end, full, diff, image, guard, last = certify(seed, delay, x, y)
    print(f"count={len(seed.black)}, delay={delay}, x={x}, y={y}, pose={end.pos} north")
    print(f"initial state sha256:{seed.digest()}")
    print(f"all marks read by {last}, end={len(end.black)}, preimage={len(full)}")
    print(f"difference={len(diff)}, image={len(image)}, closure={len(guard)}, hits=0")
    compare(end, x, y, laps)
    print(f"PASS. The guard is clear. Also checked {laps} complete laps.")


if __name__ == "__main__":
    main()
