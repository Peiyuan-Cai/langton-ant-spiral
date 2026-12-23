# A 126-cell start for an expanding spiral

[Coordinates](seed.json) · [Text grid](board.txt) · [Initial board](../../figures/flat.svg) · [Lean theorem](../../lean/FlatSeed.lean) · [Verification transcript](verification.txt)

Place a single ant at $(18,-3)$ facing east on white. Black cells turn
the ant left, white cells turn it right, and each step flips the old cell
before moving. All unlisted cells are white. In the 39-by-37 text grid,
row $i$ and column $j$ give $(j-18,22-i)$ with indices starting at zero.

The turns have **no positive eventual period**. In particular, this ant
never settles on the usual highway of period 104. This board is the starting point for a
[116-cell construction](../east/README.md) with a different spiral shape.

![The initial board, formal checkpoint and spiral twenty laps later](../../figures/flat-growth.svg)

| Step | Event |
|---:|---|
| 9,390 | The last initial mark is read. |
| 13,158 | The earliest match with any [signed rectangular suffix](../../bounds/RELEASE.md) begins at offset 6,073 of the class representative $(-6,-8)$. |
| 14,221 | The ant reaches $(-4,32)$ facing north at the entrance of the signed pair $(-2,-4)$. |
| 23,405 | The [Lean comparison](../../lean/FlatSeed/Verified.lean) begins at $(-12,40)$ facing north, the entrance of $(2,0)$. |
| 100,045 | The ant has completed another 20 laps. This is the last panel in the figure. |

The four laps between the two entrances take 2,104, 2,232, 2,360 and
2,488 turns. At the formal comparison, 773 of the 2,069 black cells
form the reference board. The 1,296 differences project to 1,193
sites. Their closure under the fold contains 1,504 sites, disjoint
from the 1,277 sites read in the square reference lap. By the
[projection argument](../../RECTANGULAR.md), none can influence any
later turn. The shape parameter $x-y=2$ distinguishes this trajectory
from the earlier square and the one-unit wide and tall examples.

## Changing the donor before shortening the sides

Start with the [127-cell board](../deep/README.md). Remove $(-9,19)$
and add $(-9,17),(-9,20),(-6,20)$. The resulting 129-cell board reaches
the same signed entrance after 15,381 steps. Compare the ordered pairs
of poses immediately before and after every crossing between columns
$-2$ and $-1$. **All 103 events agree**, even though their times can
differ. Every changed cell lies on the west side, so the same east
solution can be retained while searching for a different west half.

The west and east halves have 88 and 85 marks respectively. Together
they produce an intermediate 173-cell board at a different pose from
the [stable release](https://github.com/Peiyuan-Cai/langton-ant-spiral/tree/main).
The signed comparison now takes 14,577 turns. The
[49 subsequent edits](../../search/chronology/fourth_reductions.txt)
bring the cost down to 126. The final change toggles $(1,-3),(1,1)$,
$(3,-7)$ and $(3,-5)$.

There is a [local obstruction](../../bounds/segment126/README.md)
to further reductions. Keeping the earlier and later paths fixed in
the same frame, no replacement of a single segment by at most 46
new moves is cheaper, even when the removed segment has arbitrary
length. The checker also gives longer bounds when only four or five
initial colors can change.

Separately, [deleting any one, two or three marks](../../bounds/delete126/README.md)
without moving or turning the ant gives the standard 104 highway in
all 333,501 cases. A three-color edit that saves one mark by moving
two to one is outside this deletion test.

## Independent checks

The [verification transcript](verification.txt) at [the 126-cell commit](https://github.com/Peiyuan-Cai/langton-ant-spiral/tree/2c3eb46c3a08cc1b6c67ba3528c97651e404c9bf) records the input hashes,
the projected differences, and Lean's output after compilation. The
[grid theorem](../../lean/FlatGrid.lean) reads [board.txt](board.txt) and
proves that its board has cardinality 126 and no eventual turn period.
The two shared audit programs have since gained support for the 116-cell
target. Their historical hashes refer to that earlier commit.

Run these commands from the repository root. The Python code uses
the standard library.

```sh
python3 rectangles/flat/replay.py
python3 rectangles/check.py --laps 20
python3 rectangles/vertical.py
python3 rectangles/prove.py --check
python3 bounds/rect_release.py --seed rectangles/flat/seed.json
python3 -m unittest discover -s tests -v
```

The [standalone replay](replay.py) starts from the text grid and checks
the coordinates against both JSON and the Lean list. It uses row and
column vectors and reads the three literal turn blocks from
[Corner.Record](../../lean/Corner/Record.lean). Every turn in the next
128 laps after step 23,405 agrees. Step 1,398,637 ends at $(-268,296)$
facing north. Each turn digest covers all moves from the beginning
through the indicated step, encoded as ASCII `R` and `L` with no
separators or trailing newline. The infinite conclusion uses the
projection theorem.

The [chronological search](../../search/chronology/README.md) includes
separate commands for reconstructing the crossing lists and generating
the same two half-boards in C++. The [independent replay](../vertical.py)
combines the stored halves and verifies the projection guard for every
intermediate board using the original reference grid.

```sh
cd lean
lake build FlatSeed
lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 "$PWD/FlatSeed.lean"
lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 "$PWD/FlatGrid.lean"
lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 --run Inventory.lean FlatSeed
lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 --run KernelAudit.lean FlatSeed
```

After building we rechecked the theorem, the [text grid](../../lean/FlatGrid.lean)
and the declaration inventory. The inventory covers **1,223 safe declarations**,
including 874 theorems, from 38 local modules. It reports no local logical
axiom, skipped theorem or dependency on a skipped declaration. The final
command also passed. It replayed all 1,223 safe declarations in a fresh
kernel environment, including the eight target theorems.
See the [verification notes](../../VERIFICATION.md#checks-after-compilation).

For a negative control we copied `FlatGrid.lean` and the grid into
an isolated directory with the same relative paths. We moved the
mark at row 0, column 10 to column 9, preserving the size, population
and ant pose. The format check still passed. Lean rejected the altered
copy at `input_eq`, which compares every marked coordinate with the
proved input. The standalone reader also rejected the discrepancy
with `seed.json`. The published file was unchanged.

The board adapts [Muller's example](../../SOURCES.md#muller) under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The path
through the [133-mark square](../../records/README.md) identifies the
earlier changes.
