# Rectangular spirals

The [116-cell start](east/README.md) reaches the $(1,0)$ spiral in
22,401 steps. Its [history](east/history.py) reconstructs the horizontal
contraction and all 190 edits from the two saved halves. The
[verification transcript](east/verification.txt) covers the text grid,
the infinite comparison and the Lean proof.

## Earlier examples

The [126-cell start](flat/README.md) and [127-cell start](deep/README.md) come from shortening both vertical sides of the [133-cell square](../records/README.md) in succession. See [the crossing construction](../search/chronology/README.md). The 127-cell board has the same eventual spiral as the 145-cell example below.

The [134-cell start](slim/README.md) has two extra vertical units in the eventual spiral and a different infinite turn sequence. The [137-cell start](narrow/README.md) reaches the tall spiral with 22 fewer initial marks. The two original boards below illustrate how the horizontal and vertical extensions differ.

A **145-cell input** follows a spiral with an extra horizontal connector
on both horizontal sides. A **159-cell input** has one more vertical
than horizontal enlargement. Their infinite turn sequences cannot agree
after any shifts. Neither sequence has a suffix in common with the
original square spiral.

![One lap of each walk on a common scale](../figures/rectangles.svg)

Each connector contributes 32 turns. The north and south counts agree.
The west count always exceeds the east count by two. All four counts
increase by one after each lap, preserving the signed difference $x-y$.
Here $x$ and $y$ count extra connectors relative to the original square
lap on the horizontal and vertical sides, respectively. The
[proof of distinctness](../RECTANGULAR.md#nonperiodicity-and-distinct-turn-suffixes)
recovers this difference from the turns alone.

| File or quantity | Wide | Tall |
|---|---:|---:|
| Initial marks | [145](wide/seed.json) | [159](tall/seed.json) |
| Initial board | [Grid](wide/board.txt) · [Image](../figures/wide.svg) | [Grid](tall/board.txt) · [Image](../figures/tall.svg) |
| Head facing north | $(21,1)$ | $(21,5)$ |
| All initial marks read by step | 18,210 | 17,942 |
| Steps to comparison | 24,218 | 24,198 |
| Comparison pose, north | $(-10,40)$ | $(-10,44)$ |
| Parameters $(x,y)$ | $(1,0)$ | $(1,2)$ |
| First full lap length | 2,552 | 2,680 |
| Marks at comparison | 2,193 | 2,267 |
| Canonical board size | 757 | 789 |
| Differing cells | 1,436 | 1,478 |
| Distinct projections | 1,384 | 1,336 |
| Forward closure | 2,077 | 2,026 |
| Intersection with the first square lap | 0 | 0 |
| Changes from the parent | [87](wide/history.jsonl) | [26](tall/history.jsonl) |
| Lean theorem | [WideSeed](../lean/WideSeed.lean) | [TallSeed](../lean/TallSeed.lean) |

Both start on white. Coordinates use east as the positive first axis
and north as the positive second axis. The first grid line gives the
zero-based row and column of the ant, followed by its direction (0 for
north). All sites outside the grid are white. [RectResults](../lean/RectResults.lean)
gives the comparison theorems and a countably infinite family with
pairwise disjoint sets of infinite turn suffixes.

## Why a finite comparison suffices

The start of a rectangular lap has a [canonical board](../RECTANGULAR.md#canonical-boards).
For each difference between that board and the actual state, apply
$s$ to its first coordinate $x$ times and to its second coordinate $y$
times, where $s(u)=u+2$ for $u<0$ and $s(u)=u-2$ otherwise. Then apply
$s$ to both coordinates repeatedly, including the initial projection.
This gives a finite set because both coordinates eventually enter
$[-2,1]$. The set must miss the 1,277 cells read on the first square lap.
The [ordered histories](../RECTANGULAR.md#ordered-visits-and-colors)
identify this test with avoiding every future read. The ant then produces
the prescribed rectangular turns forever. No finite simulation length is
used as a criterion for nonperiodicity.

## Check the boards

From the repository root, with Python 3.10 or newer, run

```sh
python3 rectangles/check.py --laps 32
python3 rectangles/prove.py --check
python3 rectangles/trace.py --windows
python3 -m unittest discover -s tests -p test_rectangles.py -v
python3 figures/compare_spirals.py
```

The first command checks all seven infinite comparisons and separately
simulates later laps, comparing words, poses and the full sets of read
sites. The tests use complex numbers for positions and directions and
an arithmetic progression for inverse images. One negative control
alters a future read at the lap entrance while leaving the finite
startup untouched. Another exchanges the two axis counts.

```sh
cd lean
lake build RectResults
for f in TallSeed WideSeed TallGrid WideGrid RectResults; do
    lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 "$PWD/$f.lean"
done
lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 --run Inventory.lean RectResults
lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 --run KernelAudit.lean RectResults
```

The grid files import the text, reconstruct the actual normalized finite
set, and prove that the board has the advertised size and a white starting
cell, has no eventual period and fails the standard highway predicate.
The [post-build checks](../VERIFICATION.md#checks-after-compilation)
inspect local declarations. The fresh kernel replay for `RectResults`
checked 1,457 declarations in 50 local modules.

## How the counts fell

The [square search](../records/SEARCH.md) shortened all four sides at once.
Here we change a single pair of opposite sides. Shortening the north and
south changes $x$. Shortening the east and west changes $y$. The
[reconstruction code](../records/contract.py) translates surviving marks
only on the contracted axis. A change lists each replacement strip and its
local corrections. The scores and comparison times of separate strip
solutions are only proposals until the full board has been checked.

For the tall board, one local change takes the [159-cell square](../records/159/seed.json)
to 160 marks. Shortening the north and south changes $(2,2)$ to $(1,2)$
and increases the count to 162. The next 24 edits give 159.

For the wide board, first move $(-11,13)$ to $(-13,13)$ on the
[152-cell square](../records/152/seed.json). It saves 160 steps.
Shortening the east and west changes $(1,1)$ to $(1,0)$ and increases
the count to 155. The next 76 edits give 146. At edit 42 an extra mark
is unused during the finite startup. Every intermediate board still
passes the infinite comparison, and the final board reads every mark.

The [last nine edits](replay145.py) reach 145. An alternative reproduction
uses [two overlapping sets of changes](clip/README.md). Each set alone
keeps or increases the population. Their common three-site change costs
one mark. The symmetric difference cancels that cost twice. The combined
board has one fewer mark and waits 1,684 extra steps before its join.

## Reproduce the search

Use the GCC setup in the [square instructions](../records/SEARCH.md).
The solver accepts a rectangular index $10000+100x+y$ for $0\le x,y\le8$.
The unmodified indices 0 through 8 still select squares. The recorded
histories let readers bypass both randomized searches.

```sh
set -eu
w=$(mktemp -d)
python3 search/boards.py --prepare "$w"
python3 rectangles/trace.py --windows --export "$w" --save-edits
g++ -std=c++20 -O3 -march=native search/archive.cpp -o "$w/archive"
"$w/archive" "$w/741.in" "$w/tall-contracted.in" 10102 "$w/j" 2520 1694337 6 36600
cmp "$w/j159.in" "$w/tall.in"
"$w/archive" "$w/741.in" "$w/wide-contracted.in" 10100 "$w/h" 3421 45505 6 35100
cmp "$w/h146.in" "$w/wide-78.in"
python3 rectangles/replay145.py "$w/741.in" "$w/h146.in" "$w/final.in"
cmp "$w/final.in" "$w/wide.in"
python3 rectangles/clip/combine.py sources/gundersen741.txt "$w/combinations"
cmp "$w/combinations/northwest_northeast_xor.in" "$w/wide.in"
```

The boards adapt [Muller's seed](../SOURCES.md#muller) under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The histories
cover the changes since the linked parents. The proof builds on
Gundersen's square reference and Morihara's comparison method.
