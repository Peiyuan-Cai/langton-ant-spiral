"""Connect the two horizontal and two vertical contractions to the square log."""

import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify import Board, ROOT, load_seed, require


def read(path):
    (t, x, y, d, n), *cells = [
        tuple(map(int, line.split())) for line in path.read_text().splitlines()
    ]
    require(len(cells) == len(set(cells)) == n and 0 <= d < 4, "Invalid input")
    return Board(frozenset(cells), (x, y), d), t


def changes(source, edits, take):
    b, _ = read(source)
    lines = (ROOT / "search/chronology" / edits).read_text().splitlines()
    require(len(lines) >= take, "Short edit history")
    for row in lines[:take]:
        t, x, y, h, count, k, *numbers = map(int, row.split())
        delta = frozenset(zip(numbers[::2], numbers[1::2]))
        require(len(numbers) == 2 * k and len(delta) == k, "Bad edit length")
        b = Board(b.black ^ delta, (x, y), h)
        require(len(b.black) == count and 0 <= h < 4, "Bad edit result")
        yield b, t


def boards(a, b, c):
    """Lift each signed comparison to an entrance with nonnegative parameters."""
    for i in range(1, 70):
        seed, t = read(a / f"edit-{i}.in")
        yield seed, t if i == 1 else t + 2424, 0 if i == 1 else 1
    require(
        read(a / "edit-84.in") == read(ROOT / "search/chronology/inputs/signed138.in"),
        "First donor differs",
    )
    for i in range(1, 65):
        seed, t = read(b / f"history-{i}.in")
        yield seed, t + (2424 if i == 1 else 4848), 1 if i == 1 else 2
    for name in ("choice-1", "choice-3", "choice-7", "final-1", "final-2", "final-3"):
        seed, t = read(b / f"{name}.in")
        yield seed, t + 4848, 2
    require(
        read(b / "final-3.in") == read(ROOT / "search/chronology/inputs/cube135.in"),
        "Second donor differs",
    )
    first = c / "temporal212.in"
    seed, t = read(first)
    yield seed, t + 4720, 1
    for seed, t in changes(first, "short_reductions.txt", 61):
        yield seed, t + 4720, 1
    require((seed, t) == read(c / "temporal135.in"), "Intermediate donor differs")
    second = c / "square218.in"
    seed, t = read(second)
    yield seed, t + 4592, 0
    for seed, t in changes(second, "square_reductions.txt", 69):
        yield seed, t + 4592, 0
    require((seed, t) == read(c / "square133.in"), "Square output differs")


def reconstruct(a, b, c):
    old, _, level = load_seed(ROOT / "records/143/seed.json")
    entries = []
    for new, t, y in boards(a, b, c):
        row = dict(
            remove=sorted(old.black - new.black),
            add=sorted(new.black - old.black),
            count=len(new.black),
            steps=t,
        )
        if old.pos != new.pos:
            row["pos"] = new.pos
        if old.heading != new.heading:
            row["heading"] = new.heading
        if y != level:
            row["target"] = [0, y]
        require(old != new, "Empty change")
        entries.append(json.dumps(row, separators=(",", ":")) + "\n")
        old, level = new, y
    require(len(entries) == 271, "Missing edits")
    require(
        (old, t, level) == load_seed(ROOT / "records/133/seed.json"),
        "Final board differs",
    )
    return "".join(entries)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("first", type=Path, help="narrow.py export directory")
    parser.add_argument("second", type=Path, help="slim.py export directory")
    parser.add_argument(
        "third", type=Path, help="chronology demo and square replay directory"
    )
    args = parser.parse_args()
    sys.stdout.write(reconstruct(args.first, args.second, args.third))
