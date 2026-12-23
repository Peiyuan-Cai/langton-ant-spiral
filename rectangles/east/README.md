# A 116-cell start for Langton’s ant

[Coordinates](seed.json) · [Text grid](board.txt) · [Initial board](../../figures/east.svg) · [Lean theorem](../../lean/EastSeed.lean) · [Grid theorem](../../lean/EastGrid.lean) · [Verification transcript](verification.txt)

Start one ant at $(16,-3)$ **facing east on white**. The [116 marked
cells](seed.json) are black. All other cells of the infinite square lattice
are white. On black the ant turns left, on white it turns right, then it
flips the old cell and moves one unit.

The turn sequence has **no positive eventual period**. In particular,
the ant never settles into the standard 104-step highway. This gives an
upper bound of 116 on the minimum number of initial black cells. The
construction gives no proof of minimality.

![The initial board, comparison at step 22,401 and spiral at step 97,761](../../figures/east-growth.svg)

## Reading the input

The text header `26 32 1` gives the zero-based row and column of the
ant and its heading. The next 40 rows each have 34 characters. A mark
`X` at row $i$, column $j$ denotes the point $(j-16,23-i)$ in the JSON.
A dot denotes white. The grid only specifies the initial colors.

[EastGrid.lean](../../lean/EastGrid.lean) reads this exact file, checks the
header and dimensions, then translates and rotates the board to place
the ant at the origin facing north, as in [the formal model](../../lean/Challenge.lean).
The normalized cell is $(i-26,j-32)$. The theorem `EastGrid.statement`
proves the count, white start, nonperiodicity and highway exclusion
for the resulting set.

## When the spiral begins

Times count completed moves. The first move reads the cell at time zero.

| Step | Event |
|---:|---|
| 9,300 | The ant first reads the last of the 116 initial marks. |
| 10,709 | Its turns start matching the signed spiral at offset 932 in lap $(-5,-6)$. The preceding turn differs. |
| 11,561 | The ant reaches $(0,30)$ facing north at the entrance of $(-4,-5)$. |
| 13,473 | The search checkpoint is $(-2,32)$ facing north at $(-3,-4)$. |
| 22,401 | The formal comparison begins at $(-10,40)$ facing north at $(1,0)$. |
| 97,761 | After 20 further laps the board has 4,635 marks. |
| 1,389,441 | After 128 further laps the ant faces north at $(-266,296)$ and the board has 18,891 marks. |

The [earliest match calculation](../../bounds/RELEASE.md) works backwards
from the formal comparison. The four laps between the search checkpoint
and that comparison take 2,040, 2,168, 2,296 and 2,424 turns. The
[127-cell board](../deep/README.md) reaches the same $(1,0)$ entrance
after 22,269 turns. Both have the same infinite turn sequence from their
respective comparisons.

## Why the comparison lasts forever

At step 22,401 the ant has the right pose and **1,995 black cells**.
All 757 black cells of the canonical $(1,0)$ board are present. The
remaining 1,238 cells would matter only if the future path read one.

For $s(u)=u+2$ when $u<0$ and $s(u)=u-2$ otherwise, project each extra
cell $(a,b)$ to $(s(a),b)$. This gives 1,197 distinct points. Closing
this set under $(a,b)\mapsto(s(a),s(b))$ gives **1,551 points**. None
of them lies among the 1,277 cells read on the first square reference
lap. The [projection theorem](../../RECTANGULAR.md) implies that a future
read of any extra cell would force an intersection. Thus every subsequent
read agrees with the rectangular spiral.

[EastSeed.verified](../../lean/EastSeed/Verified.lean) combines a checked
22,401-step replay with this finite test. [EastSeed.laps](../../lean/EastSeed.lean)
then covers every lap $n\geq0$ with parameters $(1+n,n)$ and length
$2552+128n$. For each proposed period $P>0$, a sufficiently long lap
contains two different turns exactly $32P$ steps apart. This contradicts
periodicity with period $P$. The [Lean argument](../../lean/RectXY.lean)
works beyond any proposed starting time.

## How the count fell from 126 to 116

The [126-cell board](../flat/README.md) reaches a wider spiral. We
shortened both horizontal sides, recombined parts of successful paths
and allowed the ant’s starting pose to change. The [replay](history.py)
checks each stage against the infinite comparison, including temporary
increases in the initial count.

1. **Change the width.** Seven color changes produce a 127-mark donor
   with the same 79 crossings between rows 1 and 2. Shift every crossing
   two columns right for $x<-2$ and two left otherwise. The [north](north.half)
   and [south](south.half) solutions meet at all 79 shifted crossings.
   Their union has 263 marks and changes the signed entrance from
   $(-2,-4)$ to $(-3,-4)$. After 129 edits the count is back to 126
   with the new width.
2. **Combine two 123-mark boards.** Join the endpoints of every directed
   edge traversed a different number of times by the two ants. Include
   isolated sites with different initial colors. Three of the six
   components supply the second parent’s colors, giving 122 marks.
   Matching edge counts alone cannot ensure a consistent visit order.
   The replay verifies the walk and checks the component counts.
3. **Reuse the northern portion.** Taking $y\geq0$ from this 122-mark
   board and $y<0$ from the later 121-mark board gives 120. Add $(2,-6)$
   and remove $(2,-7)$ and $(4,-7)$ to reach 119. Further edits in the
   northeast bring the count down to 117.
4. **Move the start.** The last twelve edits first take the count up
   to 121. Edit 187 moves the start from $(14,1)$ east to $(16,-2)$ north.
   Edit 188 adds $(11,-7)$, bringing the count to 120. Edit 189 starts
   at $(16,-3)$ east with three marks removed. Five turns `RRRRL` then
   recover the full 120-mark state of edit 188, including the pose.
   Edit 190 removes $(11,-7)$. This mark was read on step 9,248, so its
   deletion changes the route. The new walk takes four more steps to
   reach the same signed entrance, with **116 initial marks**.

![The 117 and 116 boards share 106 marks. The last twelve edits include temporarily more expensive boards.](../../figures/east-edits.svg)

The [edit log](edits.txt) begins after joining the two halves. Line
$i$ gives the signed time, starting $x$, starting $y$, heading, resulting
count, number of toggles and the coordinate pairs to toggle from board
$i-1$. Heading 0 means north and 1 means east. The log records accepted
boards, including the saved combinations, and omits the population of
other search candidates.

## Verification

From the repository root with Python 3.10 or later, run

```sh
python3 rectangles/east/replay.py
python3 rectangles/east/history.py
python3 rectangles/check.py --laps 20
python3 rectangles/prove.py --check
python3 bounds/rect_release.py --seed rectangles/east/seed.json
python3 -m unittest discover -s tests -v
```

The [standalone replay](replay.py) compares the text grid against the
JSON and Lean coordinate list. It walks in row and column coordinates,
reading the three turn blocks from [Corner.Record](../../lean/Corner/Record.lean).
It checks every turn in five laps before the comparison and 128 after.
The SHA-256 digests cover the ASCII letters `R` and `L` from the first
turn through the reported step, without separators or a final newline.

The [history checker](history.py) starts at the published 126-cell board.
It verifies the new donor, both halves together, all 190 edits and the
second 123-mark parent. Edits 30, 50, 141 and 177 have at least one
unused initial mark at the ordinary comparison. The difference check
includes those sites. Every initial mark of the final board is read.

To regenerate the three figures, run `python3 figures/compare_spirals.py`,
`python3 figures/reduced.py` and `python3 figures/east_edits.py`.

For the formal proof use Lean 4.19.0 with the [pinned dependencies](../../lean/lake-manifest.json).

```sh
cd lean
lake build EastSeed
lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 "$PWD/EastSeed.lean"
lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 "$PWD/EastGrid.lean"
lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 --run Inventory.lean EastSeed
lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 --run KernelAudit.lean EastSeed
```

The [transcript](verification.txt) records a successful kernel replay of
**1,219 safe declarations** in 38 local modules, including 872 theorems.
The inventory found no local logical axioms. It excluded 1,119 partial
or unsafe declarations and checked that none was a theorem or a dependency
of a retained declaration. The [audit description](../../VERIFICATION.md#checks-after-compilation)
explains the trusted dependencies. The grid theorem was checked separately.

As a negative control, we moved one mark in a copy of the text file from
column 27 to column 26 of row 0. The file still had 116 marks and the same
header and dimensions. The Python comparison rejected the new coordinates.
Lean accepted the format and rejected the proof of `EastGrid.input_eq`.
After building `EastSeed`, run [the same control](control.py) from the
repository root with `python3 rectangles/east/control.py`.

This board adapts [Davi Arthur Muller’s example](../../SOURCES.md#muller)
under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proof
builds on [Benjamin Gundersen’s spiral](../../SOURCES.md#gundersen) and
[Ryo Morihara’s comparison method](../../SOURCES.md#morihara).
