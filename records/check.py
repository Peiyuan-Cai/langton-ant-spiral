"""Verify every research record, its text grid and the edits from its parent."""

import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from records.contract import reshape
from rectangles.check import certify
from search.boards import write
from search.replay import compare, path
from verify import (
    ROOT,
    Board,
    cells,
    check,
    load_seed,
    natural,
    point,
    read_json,
    require,
)

DIR = ROOT / "records"


def advance(board, change):
    """Apply one set edit. A changed pose must be explicitly recorded."""
    required = {"add", "remove", "steps", "count"}
    require(
        required <= change.keys() <= required | {"rect", "pos", "heading"},
        "Bad edit fields",
    )
    remove, add = cells(change["remove"]), cells(change["add"])
    require(remove <= board.black, "Deleting a white cell")
    require(not add & board.black, "Adding an existing mark")
    pos = point(change.get("pos", board.pos))
    h = natural(change.get("heading", board.heading))
    require(h < 4, "Invalid heading")
    new = Board((board.black - remove) | add, pos, h)
    require(new != board, "Empty edit")
    require(len(new.black) == natural(change["count"]), "Wrong edit population")
    if "rect" in change:
        box = change["rect"]
        require(
            isinstance(box, list)
            and len(box) == 4
            and all(type(x) is int for x in box)
            and box[0] <= box[2]
            and box[1] <= box[3],
            "Bad bounds",
        )
        require(
            (pos, h) == (board.pos, board.heading), "A window requires a common pose"
        )
    return new, natural(change["steps"])


def history(row):
    """Recover shared edits once from the rectangular path when present."""
    lines = []
    if "wide_edits" in row:
        length = natural(row["wide_edits"])
        wide = (ROOT / "rectangles/wide/history.jsonl").read_text().splitlines()
        require(row["parent"] == 152 and 0 < length <= len(wide), "Bad shared prefix")
        lines.extend(wide[:length])
    folder = DIR / str(natural(row["count"]))
    lines.extend((folder / "history.jsonl").read_text().splitlines())
    return lines


def test_record(row, parents, windows, export, save_edits=False):
    count = natural(row["count"])
    parent = natural(row["parent"])
    require(parent in parents and 0 < count < min(parents), "Invalid record order")
    old, delay, k = parents[parent]
    folder = DIR / str(count)
    x = y = k
    lines = history(row)
    require(lines, "Missing history")
    n_windows = 0
    for i, line in enumerate(lines, 1):
        change = read_json(line)
        if "target" in change:
            require(count == 133 and "rect" not in change, "Unexpected target change")
            pair = change.pop("target")
            require(isinstance(pair, list) and len(pair) == 2, "Invalid target")
            x, y = map(natural, pair)
            require(x == 0 and y <= 2, "Unexpected contracted target")
        if "contract" in change or "reshape" in change:
            key = "contract" if "contract" in change else "reshape"
            require(set(change) == {key, "count", "steps"}, "Invalid contraction")
            new, t, x, y = reshape(old, delay, x, y, change[key])
            require(key != "contract" or x == y, "Not a square")
            require(
                t == natural(change["steps"])
                and len(new.black) == natural(change["count"]),
                "Contraction result differs",
            )
        else:
            new, t = advance(old, change)
        if x == y:
            result, _ = check(new, t, x)
        else:
            certify(new, t, x, y, require_reads=False)
        if export and save_edits:
            write(export / f"edit-{parent}-{i}.in", new, t)
        if export and "contract" in change:
            write(export / f"contract-{parent}-{i}.in", new, t)
        if "rect" in change:
            if windows:
                compare(old, new, path(old, delay), path(new, t), change)
            n_windows += 1
        old, delay = new, t
    require(x == y, "Expected a square at the end")
    k = x
    require(
        load_seed(folder / "seed.json") == (old, delay, k),
        "History does not reach seed",
    )
    require(old.grid().encode() == (folder / "board.txt").read_bytes(), "Grid differs")
    require(
        result["count"] == count and result["sha256"] == row["sha256"], "Record differs"
    )
    require(not result["unread_initial"], "Unused initial black cell")
    parents[count] = old, delay, k
    if export:
        write(export / f"{count}.in", old, delay)
    print(
        f"{parent} -> {count}: edits={i}, windows={n_windows}, "
        f"T={delay}, difference={result['differences']}, closure={result['closure']}, "
        f"hits={result['hits']}, all marks read by {result['all_read_by']}"
    )
    return i


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--windows", action="store_true", help="check exterior words and residues"
    )
    ap.add_argument(
        "--export", type=Path, metavar="DIR", help="write verified optimizer inputs"
    )
    ap.add_argument(
        "--save-edits", action="store_true", help="export intermediate boards too"
    )
    args = ap.parse_args()
    if args.save_edits and not args.export:
        ap.error("--save-edits requires --export")
    if args.export:
        args.export.mkdir(parents=True, exist_ok=True)
    seed = load_seed(ROOT / "seed.json")
    require(
        seed[0].digest()
        == "cafa88fc10afcc569a8cf367988bcc17a72d9476b0dc5071935f6ab9dfa52027",
        "Wrong 173-cell baseline",
    )
    check(*seed)
    parents = {173: seed}
    index = read_json((DIR / "index.json").read_text())
    require(index, "Empty record list")
    edits = sum(
        test_record(row, parents, args.windows, args.export, args.save_edits)
        for row in index
    )
    print(
        f"PASS: {edits} edits, {len(index)} records. Smallest checked here: {min(parents)}."
    )


if __name__ == "__main__":
    main()
