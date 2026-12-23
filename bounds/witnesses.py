"""Forward verification of bounded.cpp witnesses, independent of the reverse tree.

Read JSON lines on stdin from the repository root. The candidate need only join
in the middle of a lap. Compare the remaining reads in that lap explicitly,
then use the future footprint from the start of the NEXT lap.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify import Board, close, lap_start, project, read_json, reference, require, run, target


def at_phase(entry):
    seed = Board.parse(entry)
    phase, delay = entry["phase"], entry["delay"]
    require(type(phase) is int and phase >= 0, "Bad phase")
    k = 0
    while lap_start(k+1) <= phase:
        k += 1
    current, _, _ = run(seed, delay)
    ref, _, _ = run(reference(), phase)
    require(type(entry["count"]) is int and len(seed.black) == entry["count"], "Bad population")
    require((current.pos, current.heading) == (ref.pos, ref.heading), "Wrong join pose")
    diff = current.black ^ ref.black
    _, remaining, _ = run(ref, lap_start(k+1)-phase)
    require(diff.isdisjoint(remaining), "Collision in current lap")
    _, _, first = target(0)
    require(close(project(z, k+1) for z in diff).isdisjoint(first), "Collision in later laps")
    print(f"PASS  delay {delay:3d}   minimum witness {len(seed.black)}   phase {phase}")


def main():
    last_delay, last_n = -1, 10**9
    for line in sys.stdin:
        entry = read_json(line)
        require(last_delay >= 0 or entry["delay"] == 0, "Missing direct start")
        require(entry["delay"] > last_delay and entry["count"] < last_n, "Wrong order")
        at_phase(entry)
        last_delay, last_n = entry["delay"], entry["count"]
    require(last_delay >= 0, "No data")


if __name__ == "__main__":
    main()
