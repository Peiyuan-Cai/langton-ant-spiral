#!/usr/bin/env python3
"""Verify example seeds in the source frames. No network access is needed."""
import argparse
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify import Board, check, muller, pinned, read_json, reference, require

MORIHARA = {
    385: (17542, 916, 1417, "27d5ff0da20f60bbc96cc243dc86a83501dbb4c53aea4d3e66f7976c81a8b2c7"),
    487: (18487, 1079, 1502, "2b3fd4f1213cf1d6b9fcd6fecab8c268b4eb3ed4e4db594e27e6040557604eed"),
}
ELLWOOD = "2e4a80b3d3a3d169b2cf25752ba143af4231922d3794a1b7dfea201606a47b32"


def validate(board, n, steps, k, difference, closure):
    result, _ = check(board, steps, k)
    require((result["count"], result["differences"], result["closure"]) ==
            (n, difference, closure), "Unexpected certificate statistics")
    print(f"PASS  {n} black  step {steps:5d}  lap {k}  difference {difference:4d}  closure {closure:4d}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ellwood", type=Path, help="Path to the pinned cells_231.json")
    args = parser.parse_args()
    validate(reference(), 741, 0, 0, 0, 0)
    for n, (steps, difference, closure, checksum) in MORIHARA.items():
        data = read_json("\n".join(pinned(f"morihara{n}.json", checksum)))
        require(data["steps"] == steps, "Unexpected delay")
        validate(Board.parse(data), n, steps, 0, difference, closure)
    validate(muller(), 233, 26458, 3, 1308, 1650)
    if args.ellwood:
        contents = args.ellwood.read_bytes()
        require(sha256(contents).hexdigest() == ELLWOOD, "Unexpected 231-cell data")
        data = read_json(contents)
        require(data["heading"] == "north", "Unexpected heading")
        board = Board.parse(dict(pos=data["start"], black=data["cells"], heading=0))
        validate(board, 231, 21310, 0, 1278, 1999)
    else:
        print("SKIP  Ellwood data not supplied")


if __name__ == "__main__":
    main()
