"""Recreate finite temporal compression examples and optionally rerun the search."""
import argparse
from pathlib import Path
import subprocess

from replay import check, combine, replay_half, trace
from target import write_goal

HERE = Path(__file__).resolve().parent
DONOR = HERE / "inputs" / "signed138.in"
FOLD = HERE / "inputs" / "fold147.in"
CUBE = HERE / "inputs" / "cube135.in"
CASES = (
    ("short_east", CUBE, (-2, -1), (0, 1, -2, 0, 580, 23, 46, 2, 16000000,
                                    8, 2, 4800, 5350, 2870, 3470, 0)),
    ("short_west", CUBE, (-2, -1), (0, -1, 1, 0, 690, 24, 31, 2, 7000000,
                                    8, 2, 1300, 1850, 1800, 2650, 0)),
    ("east", DONOR, (-1, -1), (0, 1, 0, 0, 350, 15, 51, 2, 1800000,
                               10, 2, 3000, 3900, 5300, 5500)),
    ("west", DONOR, (-1, -1), (0, -1, -1, 0, 740, 26, 10, 0, 3000000,
                               0, 0, 0, 0, 0, 0)),
    ("south", FOLD, (-2, 0), (1, -1, 4, -6, 119, 21, 26, 0, 149000)),
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path, help="Pinned gundersen741.txt")
    parser.add_argument("work", type=Path, help="Separate output directory")
    parser.add_argument("--search", type=Path, help="Compiled search executable")
    args = parser.parse_args()
    work = args.work.resolve()
    check(work != HERE / "examples", "Use a separate work directory")
    work.mkdir(parents=True, exist_ok=True)
    goals = {}
    for pair in ((-1, 0), (-1, -1), (-2, 0), (-2, -1), (0, 0), (0, 1)):
        dst = work / f"{pair[0]}_{pair[1]}.goal"
        write_goal(args.reference, dst, *pair)
        goals[pair] = dst
    for path in (DONOR, FOLD):
        trace(path, goals[-1, 0])

    trace(CUBE, goals[-2, 0])
    examples = HERE / "examples"
    if args.search:
        for name, donor, pair, params in CASES:
            subprocess.run([args.search.resolve(), goals[pair], donor, work / name,
                            *map(str, params)], check=True)
            for ext in (".half", ".plan"):
                check((work / name).with_suffix(ext).read_bytes() ==
                      (examples / name).with_suffix(ext).read_bytes(),
                      "Search output differs from stored witness")
        examples = work

    compact = work / "temporal212.in"
    combine(goals[-2, -1], CUBE, examples / "short_east", examples / "short_west", compact)
    result = work / "temporal199.in"
    combine(goals[-1, -1], DONOR, examples / "east", examples / "west", result)
    replay_half(goals[-2, 0], FOLD, examples / "south")
    # The square is also required to pass the original paper comparison
    # after exactly 2360 further steps.
    lines = result.read_text().splitlines()
    data = lines[0].split()
    data[0] = str(int(data[0]) + 2360)
    lines[0] = " ".join(data)
    lifted = work / "temporal199_lifted.in"
    lifted.write_text("\n".join(lines) + "\n")
    trace(lifted, goals[0, 0])
    print(f"{lifted}  lap zero reached in {data[0]} steps")


if __name__ == "__main__":
    main()
