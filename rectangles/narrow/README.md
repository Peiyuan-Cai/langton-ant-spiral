# A 137-cell start for the tall spiral

[Coordinates](seed.json) · [Text grid](board.txt) · [Initial board](../../figures/narrow.svg) · [Proof](../../lean/NarrowSeed.lean) · [92 edits](history.jsonl)

The ant starts at $(20,2)$ on white facing north. It has read every
initially black cell by step 12,813. At step **18,616** it is at
$(-6,40)$ facing north. It follows the 2,424-turn
[shortened lap](../../bounds/FRONTIER.md) with parameters $(-1,0)$.
The next entrance, $(0,1)$ at $(-8,42)$ facing north, comes at step
**21,040**. That is the checkpoint in the JSON and the Lean proof.

The 2,025 black cells at the checkpoint differ from the 757-cell target
at 1,268 sites. Projecting once on the vertical axis leaves 1,242
sites. Their closure under the square partner map contains 1,901 sites.
It misses the 1,277 sites read during the first reference lap. The
[projection theorem](../../RECTANGULAR.md) then gives every future lap.
This is the same eventual turn sequence as the [159-cell
start](../tall/seed.json), with a different startup time.

## From the square to a shorter rectangle

The parent is the [143-cell square](../../records/143/seed.json). A
temporary increase in the population creates room to shorten both
horizontal sides. The program slides points toward a central strip by
two units on either side, with the cuts depending on the row. The
second line of the history specifies both cuts, the middle rows and
all corrections. It records the change in travel time on each side.
Every claim of a join is checked by a full forward replay.

| History row | Initial marks | Steps | Entrance | Change |
|---:|---:|---:|---|---|
| 1 | 148 | 20,634 | $(0,0)$ | Modify the center of the parent |
| 2 | 151 | 19,922 | $(-1,0)$ | Shorten the horizontal sides |
| 47 | 144 | 19,722 | $(-1,0)$ | Replace local excursions |
| 69 | 140 | 18,402 | $(-1,0)$ | Recombine several edits |
| 84 | 138 | 19,186 | $(-1,0)$ | Use a different initial patch |
| 85 | 138 | 19,184 | $(-1,0)$ | Change the starting pose |
| 92 | 137 | 18,616 | $(-1,0)$ | Remove one net mark |

At row 85, remove $(18,0),(22,-7)$ and add $(17,1),(18,-5)$. Move the
initial position from $(17,1)$ to $(20,2)$, keeping the heading north.
The ordered exterior reads outside $[17,22]\times[-10,2]$ are unchanged.
The new pose changes which local paths are possible in later searches.
Row 57 has an initial mark still unread at its comparison. The last
board has none.

## Check and rebuild

Run from the repository root. Python 3.10 or later suffices. The first
command replays every edit, checks each specified local window and
recomputes both search masks. The short and long paths below start at
row 47. Both recover the same final coordinates.

```sh
d=$(mktemp -d)
python3 rectangles/narrow.py --windows --export "$d"
p=search/profiles
python3 "$p/audit_mobile.py" "$d/m1_0.goal" "$d/edit-47.in" "$p/short137.jsonl" "$d/shortcut.in"
tail -45 rectangles/narrow/history.jsonl > "$d/45.jsonl"
python3 "$p/audit_mobile.py" "$d/m1_0.goal" "$d/edit-47.in" "$d/45.jsonl" "$d/full.in"
cmp "$d/shortcut.in" "$d/result.in"
cmp "$d/full.in" "$d/result.in"
python3 rectangles/check.py --laps 32
python3 rectangles/prove.py --check
python3 -m unittest discover -s tests -p test_rectangles.py -v
```

The independent tests use complex-vector motion. To verify the infinite
claim, run the following from the repository root.

```sh
cd lean
lake build NarrowSeed
lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 NarrowSeed.lean
lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 "$PWD/NarrowGrid.lean"
lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 --run Inventory.lean NarrowSeed
lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 --run KernelAudit.lean NarrowSeed
```

The build, root file, [absolute grid proof](../../lean/NarrowGrid.lean)
and inventory passed. The inventory contains 1,219 logical declarations
in 38 modules, including 872 theorems. It found no local logical axiom,
skipped theorem or dependency on a skipped declaration. The last command
also replayed all 1,219 safe declarations in a fresh kernel environment.

## Repeat the search after row 47

Use the same `d` from the first block in a shell at the repository root.
The C++17 programs take archives of candidate changes, validate them
against the target and try new local trajectories. The identifiers
1,148 and 1,101 select explicit masks. The first protects 12,746 sites
at $(-1,0)$. The second protects 12,258 at $(0,1)$. A later checkpoint
allows more changes during the startup. See [how the profiles
work](../../search/profiles/README.md).

```sh
set -eu
p=search/profiles
g="$d/m1_0.goal"
g++ -std=c++17 -O3 -Wall -Wextra -march=native "$p/profile.cpp" -o "$d/profile"
g++ -std=c++17 -O3 -Wall -Wextra -march=native "$p/launch.cpp" -o "$d/launch"
"$d/profile" "$g" "$d/edit-47.in" 1148 "$d/p144" 125 610833 7 31000 "$p/signedB.arc"
"$d/profile" "$g" "$d/p144143.in" 1148 "$d/p143" 468 610837 7 30300 "$p/ps143_warm.arc"
"$d/profile" "$g" "$d/p143142.in" 1148 "$d/p142" 2758 610841 7 30300 "$p/ps142_warm.arc"
"$d/profile" "$g" "$d/p142141.in" 1148 "$d/p141" 1 610843 7 30300 "$p/ps141_finish.arc"
cmp "$d/p141140.in" "$d/edit-69.in"
"$d/profile" "$g" "$d/p141140.in" 1148 "$d/p140" 6995 610847 7 30300 "$p/ps140_warm.arc"
"$d/profile" "$g" "$d/p140139.in" 1148 "$d/p139" 599 610849 7 30300 "$p/ps139_warm.arc"
cmp "$d/p139138.in" "$d/edit-84.in"
"$d/launch" "$d/0_1.goal" "$d/late-84.in" "$d/trial" 1473 274918 9700 3 "$p/signed138_plus1.arc"
python3 "$p/replay_pose.py" "$d/late-84.in" "$d/0_1.goal" "$d/trial.poses" "$d/moved.in"
cmp "$d/moved.in" "$d/late-85.in"
"$d/profile" "$d/0_1.goal" "$d/moved.in" 1101 "$d/found" 1489 72349 6 30600 "$p/mb138_warm.arc"
cmp "$d/found137.in" "$d/late-92.in"
echo 'Profile and changed starting pose both reproduced.'
```

The iteration numbers use GCC and libstdc++ on x86-64. The search
can depend on implementation details of the compiler and standard
library. The saved histories need no randomness or compiler.

This board adapts [Muller's example](../../SOURCES.md#muller) under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The
[earlier changes](../../records/README.md) lead to the 143-cell parent.
