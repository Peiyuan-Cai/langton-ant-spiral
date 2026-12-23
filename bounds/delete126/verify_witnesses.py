"""Audit a deletion ledger using integer coordinates and translated support sets."""
import argparse
import hashlib
from itertools import combinations, zip_longest
import json
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
DIGEST = "8a44d1f8c9f527742f1c260a5fb5f0639be5a8dd84dce5b37723ec245950287b"
STANDARD = b"LLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLLLLRRLLRRRRLLRRLRLLRLLRLRLLRRRRLLRLLRRRRLLRRRR"
DELTA = ((0, 1), (1, 0), (0, -1), (-1, 0))


def require(ok, why):
    if not ok:
        raise ValueError(why)


def load():
    data = (HERE / "ce126.in").read_bytes()
    require(hashlib.sha256(data).hexdigest() == DIGEST, "Unexpected reference grid")
    header, *cells = [tuple(map(int, line.split())) for line in data.decode().splitlines()]
    require(header == (23405, 18, -3, 1, 126), "Wrong seed header")
    require(len(set(cells)) == len(cells) == 126, "Wrong mark count")
    return cells


def move(p, board):
    point = p[:2]
    bit = point in board
    if bit:
        board.remove(point)
    else:
        board.add(point)
    direction = (p[2] + (-1 if bit else 1)) % 4
    dx, dy = DELTA[direction]
    return (p[0] + dx, p[1] + dy, direction), bit


def verify(cells, remove, witness):
    start, x, y, d, dx, dy = witness
    board = set(cells) - {cells[i] for i in remove}
    pose = (18, -3, 1)
    for _ in range(start):
        pose, _ = move(pose, board)
    require(pose == (x, y, d), f"Start pose mismatch at {remove}")

    translated = {(u + dx, v + dy) for u, v in board}
    footprint = set()
    turns = bytearray()
    for _ in range(104):
        footprint.add(pose[:2])
        pose, bit = move(pose, board)
        turns.append(bit)
    require(pose == (x + dx, y + dy, d), f"Wrong displacement at {remove}")
    letters = bytes(b"RL"[bit] for bit in turns)
    require(letters in STANDARD * 2, f"Unexpected highway word at {remove}")
    for k in (1, 2, 4, 8, 13, 26, 52):
        require(turns != turns[:k] * (104 // k), f"Nonprimitive word at {remove}")

    # Rotate each axis sign so one period adds (+2,+2).
    # Cells on one translation line share both u-v and the parity of u.
    def line(p):
        u, v = p[0] * (dx // 2), p[1] * (dy // 2)
        return (u - v, u % 2), u

    lowest = {}
    for p in footprint:
        key, u = line(p)
        lowest[key] = min(u, lowest.get(key, u))
    for p in board ^ translated:
        key, u = line(p)
        require(key not in lowest or u <= lowest[key], f"Future read conflict at {remove}")


def audit(folder, count, stride):
    cells = load()
    path = folder / f"{count}.ledger"
    data = json.loads((folder / f"{count}.json").read_text())
    total = comb(126, count)
    require(data["deleted"] == count and data["cases"] == total, "Incorrect counts")
    require(data["unresolved"] == 0, "The survey contains unresolved cases")
    histogram = [0] * 4
    best = -1
    worst = None
    selected = 0
    with path.open() as stream:
        for row, (indices, line) in enumerate(zip_longest(combinations(range(126), count), stream)):
            require(line is not None and indices is not None, "Incorrect ledger size")
            fields = tuple(map(int, line.split()))
            require(len(fields) == count + 6 and fields[:count] == indices, f"Wrong row {row}")
            witness = fields[count:]
            t, x, y, heading, dx, dy = witness
            require(0 <= t < 4800 * 104 and t % 104 == 0, f"Bad time on line {row + 1}")
            require(abs(dx) == abs(dy) == 2 and heading in range(4), f"Bad pose on line {row + 1}")
            histogram[2 * (dx > 0) + (dy > 0)] += 1
            if t > best:
                best, worst = t, list(indices)
            if row % stride == 0 or row == total - 1 or list(indices) == data["indices"]:
                verify(cells, indices, witness)
                selected += 1
    require(best == data["latest_start"] and worst == data["indices"], "Incorrect latest start")
    require(histogram == data["SW_NW_SE_NE"], "Incorrect displacement totals")
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    print(f"{count} deletions  {total} ledger entries, {selected} independent replays, sha256 {digest}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("counts", nargs="+", type=int, choices=[1, 2, 3])
    parser.add_argument("--stride", type=int, default=1,
                        help="Replay every n-th case, plus the last case and the longest witness")
    args = parser.parse_args()
    require(args.stride > 0, "Stride must be positive")
    for count in args.counts:
        audit(args.folder, count, args.stride)
