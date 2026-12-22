# A 133-cell seed for the square spiral

[Coordinates](133/seed.json) · [Text grid](133/board.txt) · [Initial board](../figures/current.svg) · [Lean theorem](../lean/RecordSeed.lean)

The ant starts at $(18, 1)$ facing east on a white cell.
It turns right on white or left on black, flips the cell, then moves one
unit. All unlisted sites are white. The grid is 47 rows by 37 columns.
Row $i$ and column $j$, counted from zero, give $(j-18,26-i)$.

After **20,637** moves the ant and Gundersen's reference at step
**0** both face north at $(-8, 40)$. This is the beginning of
reference lap 0. Their boards differ at 1,215 cells. At lap zero the projection leaves the 1,215 sites unchanged.
The closure under further applications
contains 1,841 sites and misses all 1,277 first-lap sites. Thus none of
the differences can be read in any future lap. The [comparison argument](../README.md#why-the-spiral-continues-forever)
works with the appropriate power of the partner map for each lap.

The common turn sequence starts at steps 20,637 and 0. There is no earlier reference turn. Two different lags would make the reference eventually periodic.

All initial black cells are read in the first 10,710 steps.
`RecordSeed.prefix_bound` proves that any board producing that exact prefix
requires at least 133 initial black cells. A different prefix could use fewer.
This gives an **upper bound of 133**. The global
minimum is unknown.

## Reproduce the checks

Run from the repository root. The Python checks use the standard library.

```sh
python3 verify.py records/133/seed.json
python3 records/check.py --windows
python3 records/prove.py --check
python3 -m unittest discover -s tests -v
python3 figures/research.py
```

The tests use a separate complex-vector implementation of the ant. They
check the earliest matching turns, the coordinate list, text grid, replay
checkpoints and projected guard. Negative cases include deleting the last
initial mark read and changing the comparison time.

The 133-cell target was built with Lean 4.19.0. We checked its root source
again after compilation at trust level zero, proved the text grid statement
and checked the declaration inventory. No theorem was skipped and no
local logical axiom was found.

The final command below is an additional optional check. It replays every
safe local declaration in a fresh Lean environment. The results above
cover the preceding commands.

```sh
cd lean
lake build RecordSeed
lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 RecordSeed.lean
lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 "$PWD/RecordGrid.lean"
lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 --run Inventory.lean RecordSeed
lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 --run KernelAudit.lean RecordSeed
```

Use an absolute filename for the grid check so Lean can resolve the
relative location of `board.txt`. The file [RecordGrid.lean](../lean/RecordGrid.lean)
reads the text and proves the count, starting colour, nonperiodicity and
exclusion of the highway for that board. The [trust assumptions](../VERIFICATION.md#checks-after-compilation)
are the same as for the release.

[Fast.lean](../lean/SmallSeed/Fast.lean) implements a flat index for the
prefix computation. `Fast.sound` reduces each successful run to the
original evaluator. An attempt to step from a buffer edge fails. The ant
in the theorem has no boundary. The projection proof handles the entire
infinite future.

## How the search progressed

Each row links to the initial board and all changes from the named parent.
`T` counts moves until the comparison. The final column counts the moves
needed to read every initial black cell. All 595 changes have been checked
by reconstructing the board and certifying its join independently.

| Cells | Parent | Edits | T | Lap | Differences | Closure | All read by |
|---:|---:|---:|---:|---:|---:|---:|---:|
| [172](172/seed.json) | 173 | [4](172/history.jsonl) | 26,366 | 3 | 1,349 | 1,698 | 19,946 |
| [171](171/seed.json) | 172 | [15](171/history.jsonl) | 25,746 | 3 | 1,332 | 1,703 | 19,326 |
| [170](170/seed.json) | 171 | [11](170/history.jsonl) | 25,986 | 3 | 1,333 | 1,705 | 19,566 |
| [169](169/seed.json) | 170 | [12](169/history.jsonl) | 26,254 | 3 | 1,382 | 1,704 | 20,062 |
| [168](168/seed.json) | 169 | [20](168/history.jsonl) | 26,002 | 3 | 1,363 | 1,687 | 19,894 |
| [167](167/seed.json) | 168 | [12](167/history.jsonl) | 26,298 | 3 | 1,364 | 1,683 | 20,190 |
| [166](166/seed.json) | 167 | [10](166/history.jsonl) | 24,958 | 2 | 1,349 | 1,763 | 19,138 |
| [165](165/seed.json) | 166 | [1](165/history.jsonl) | 25,258 | 2 | 1,340 | 1,767 | 19,438 |
| [164](164/seed.json) | 165 | [12](164/history.jsonl) | 24,854 | 2 | 1,343 | 1,774 | 19,034 |
| [163](163/seed.json) | 164 | [20](163/history.jsonl) | 25,614 | 2 | 1,392 | 1,807 | 19,198 |
| [162](162/seed.json) | 163 | [17](162/history.jsonl) | 25,102 | 2 | 1,395 | 1,801 | 18,686 |
| [161](161/seed.json) | 162 | [7](161/history.jsonl) | 25,270 | 2 | 1,390 | 1,806 | 18,854 |
| [160](160/seed.json) | 161 | [11](160/history.jsonl) | 24,950 | 2 | 1,377 | 1,801 | 18,534 |
| [159](159/seed.json) | 160 | [10](159/history.jsonl) | 25,298 | 2 | 1,384 | 1,804 | 18,882 |
| [158](158/seed.json) | 159 | [21](158/history.jsonl) | 23,430 | 1 | 1,331 | 1,941 | 17,302 |
| [157](157/seed.json) | 158 | [2](157/history.jsonl) | 23,454 | 1 | 1,338 | 1,947 | 17,326 |
| [156](156/seed.json) | 157 | [1](156/history.jsonl) | 23,502 | 1 | 1,337 | 1,952 | 17,374 |
| [155](155/seed.json) | 156 | [1](155/history.jsonl) | 23,426 | 1 | 1,316 | 1,911 | 17,298 |
| [154](154/seed.json) | 155 | [15](154/history.jsonl) | 23,394 | 1 | 1,311 | 1,903 | 17,266 |
| [152](152/seed.json) | 154 | [3](152/history.jsonl) | 23,286 | 1 | 1,297 | 1,891 | 17,158 |
| [146](146/seed.json) | 152 | [78](../rectangles/wide/history.jsonl) + [2](146/history.jsonl) | 20,406 | 0 | 1,289 | 2,082 | 15,162 |
| [145](145/seed.json) | 146 | [1](145/history.jsonl) | 20,586 | 0 | 1,284 | 2,079 | 15,342 |
| [144](144/seed.json) | 145 | [6](144/history.jsonl) | 21,102 | 0 | 1,315 | 2,098 | 15,850 |
| [143](143/seed.json) | 144 | [28](143/history.jsonl) | 21,430 | 0 | 1,318 | 2,092 | 16,178 |
| [142](142/seed.json) | 143 | [4](142/history.jsonl) | 20,978 | 0 | 1,289 | 2,105 | 15,726 |
| [133](133/seed.json) | 143 | [271](133/history.jsonl) | 20,637 | 0 | 1,215 | 1,841 | 10,710 |

The [146-cell history](146/history.jsonl) starts after the first 78 edits of
the [wide search](../rectangles/wide/history.jsonl). The verifier reads that
part from the shared file. The [crossing lists](../search/mosaic/README.md)
and [local changes](../search/profiles/README.md) give two steps on the
path to 142. The route to **133** branches at **143**. It uses the first
part of the [137-cell](../rectangles/narrow/README.md) and
[134-cell](../rectangles/slim/README.md) searches, then shortens the
vertical sides twice. The [chronological construction](../search/chronology/README.md)
allows two visits to the same cell to move in different directions.
[Rebuilding the history](chronology.py) gives all 271 edits from 143.
The plot follows only the 591 edits on the route to 133. The table also
includes the four edits on the branch to 142.

![Changes in population and duration on the path to the latest seed](../figures/research-edits.svg)

The early drop from 173 to 172 removed $(-29,-8),(-28,-7),(-23,-3)$
and added $(-24,-6),(-23,-5)$ over four edits. The population went through
173, 174 and 175 before reaching 172. Next, adding $(-2,21)$ alone cut the
time to the comparison pose by 1,012 moves. These changes explain how the
search proceeds despite the [pure deletion result](../bounds/DELETIONS.md).
See the [search instructions](SEARCH.md) for the exact commands.

The checked-in `RecordSeed` and `RecordGrid` sources prove the latest entry.
The other rows are verified with the finite comparison checker. To generate
the same kind of Lean proof for an earlier row in a disposable checkout,
run `python3 records/prove.py --count 172` from the root and repeat the
Lean commands. `python3 records/prove.py` restores the latest sources.
The top-level `seed.json`, `board.txt`, `SmallSeed` and paper refer to
the [stable 173-cell release](https://github.com/Peiyuan-Cai/langton-ant-spiral/tree/main).

All records adapt [Davi Arthur Muller’s board](../SOURCES.md#muller) under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The logs identify
the changes. The proof uses Benjamin Gundersen’s reference theorem and the
finite coupling method of Ryo Morihara.
