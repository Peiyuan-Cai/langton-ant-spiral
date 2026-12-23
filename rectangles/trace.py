"""Reconstruct the rectangular seeds, certifying every intermediate board."""

import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from records.check import advance
from records.contract import reshape
from rectangles.check import DIR, certify, load
from search.boards import write
from search.replay import compare, path
from verify import ROOT, load_seed, natural, read_json, require


def replay(name, parent, windows=False, export=None, save_edits=False):
    seed, delay, k = load_seed(ROOT / "records" / str(parent) / "seed.json")
    x, y = k, k
    edits = (DIR / name / "history.jsonl").read_text().splitlines()
    require(edits, "Empty history")
    unread = []
    for j, line in enumerate(edits, 1):
        row = read_json(line)
        if "reshape" in row:
            require(
                set(row) == {"reshape", "count", "steps"}, "Invalid geometry change"
            )
            after, steps, x, y = reshape(seed, delay, x, y, row["reshape"])
            require(
                (len(after.black), steps)
                == (natural(row["count"]), natural(row["steps"])),
                "Geometry has unexpected count or duration",
            )
            if export:
                write(export / f"{name}-contracted.in", after, steps)
        else:
            after, steps = advance(seed, row)
            if windows and "rect" in row:
                compare(seed, after, path(seed, delay), path(after, steps), row)
        # A temporary extra mark may remain unread. Always check all
        # future-sensitive cells and insist on full coverage at the end.
        last = certify(after, steps, x, y, require_reads=False)[-1]
        if last is None:
            unread.append(j)
        if export and save_edits:
            write(export / f"{name}-{j}.in", after, steps)
        seed, delay = after, steps
    require(
        (seed, delay, x, y) == load(name), "History does not reach its declared target"
    )
    require(len(edits) not in unread, "Last board has an unread mark")
    if export:
        write(export / f"{name}.in", seed, delay)
    print(
        f"{name} from {parent}: {len(edits)} edits, {len(seed.black)} marks, "
        f"{delay} steps, x={x}, y={y}, unused initial marks on edits {unread}"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--windows", action="store_true", help="check ordered exterior traces"
    )
    parser.add_argument(
        "--export", type=Path, help="write verified inputs for the search programs"
    )
    parser.add_argument(
        "--save-edits", action="store_true", help="save all intermediate inputs"
    )
    args = parser.parse_args()
    if args.save_edits and not args.export:
        parser.error("--save-edits requires --export")
    if args.export:
        args.export.mkdir(parents=True, exist_ok=True)
    replay("tall", 159, args.windows, args.export, args.save_edits)
    replay("wide", 152, args.windows, args.export, args.save_edits)
