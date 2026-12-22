# A 134-cell start two horizontal contractions in

[Coordinates](seed.json) · [Text grid](board.txt) · [Initial board](../../figures/slim.svg) · [Lean proof](../../lean/SlimSeed.lean)

The ant starts at $(18,2)$ facing north on white. Every initial mark is
read within 12,695 steps. It reaches $(-4,40)$ facing north after 18,196
steps, then follows laps $(-2,0)$ and $(-1,1)$ of lengths 2,360 and 2,488.
The [formal comparison](../../lean/SlimSeed/Verified.lean) is at step
**23,044** at $(-8,44)$ facing north, the entrance of lap $(0,2)$.

![The initial marks, certified comparison and later expansion](../../figures/slim-growth.svg)

The 2,110 black cells at comparison include the 773-cell reference.
The 1,337 differing sites project to 1,263. Closing them under the
partner map leaves 1,778 sites, disjoint from all 1,277 first-lap sites.
The [proof of permanent agreement](../../RECTANGULAR.md) gives a spiral
with shape index $x-y=-2$. Its infinite turn sequence has no common
suffix with the square, tall or wide examples.

## Three compatible changes

Start at row 69 of the [first contraction](../narrow/README.md).
[One neutral edit](history.jsonl) changes the time from 18,402 to
18,490. Shorten both horizontal sides by another 32-turn connector
each. The count rises from 140 to 149 and the new checkpoint is reached
in 17,550 steps. The next 62 edits bring the count back to 140 at step
18,338. Rows 23, 40, 44 and 45 of this history contain initial marks
still unread at the later comparison.

The next [three changes](changes.json) were found separately on this
same 140-cell board. Their supports are disjoint. Disjoint changes to
the input can still alter the same piece of the trajectory, so the
[checker](../slim.py) runs all eight combinations and checks both the
delay and continuation for each one.

| Region | Remove | Add | Change in delay |
|---|---:|---:|---:|
| Southwest | 3 | 2 | +20 |
| Southeast | 5 | 4 | −20 |
| Starting position and nearby cells | 7 | 6 | −330 |
| Together | 15 | 12 | −330 |

The start moves from $(15,1)$ to $(18,2)$. Using all three changes gives
137 marks and a delay of 18,008. The [last ten edits](final.jsonl)
first lower the population to 135 and finally to 134.

## A local optimum inside the search

The first three of those ten edits effectively flip eight cells in
$[-8,1]\times[-21,-16]$. The ant enters the rectangle 35 times. The
new interior consumes 264 turns instead of 192. The 17,816 exterior
reads, including their positions, headings and colors, are identical.
A [second solver](../../search/south/README.md) recovers the 135-cell
input directly by choosing the color of each interior site on its first
visit. This calculation visited 1,419,289 search nodes.

With the other cells and the pose fixed, [enumerating all 256
subsets](../subsets.py) of the eight flips gives just four ways to reach
the prescribed inner entrance by step 23,608 and follow the required
infinite tail. The unique minimum is 135. The 134-cell board uses
locations outside those eight sites. No global minimum follows.

## Reproduction

Run from the repository root with Python 3.10 or later.

```sh
d=$(mktemp -d)
python3 rectangles/slim.py --windows --export "$d"
python3 rectangles/subsets.py
python3 rectangles/check.py --laps 32
python3 rectangles/prove.py --check
python3 -m unittest discover -s tests -p test_rectangles.py -v
python3 figures/reduced.py
```

The optional C++17 search uses the saved profile archives and a
reconstructed goal with 13,011 protected sites. Of these, 709 must
be black. The commands assume the same `d`. The listed iteration
counts were tested with GCC and libstdc++ on x86-64.

```sh
set -eu
g++ -std=c++17 -O3 -march=native search/profiles/profile.cpp -o "$d/profile"
p=search/profiles
"$d/profile" "$d/m2_0.goal" "$d/choice-7.in" 1128 "$d/cube" 458 852304 7 34000 "$p/cube137warm.arc"
cmp "$d/cube135.in" "$d/final-3.in"
"$d/profile" "$d/m2_0.goal" "$d/cube135.in" 1128 "$d/another" 9487 821345 7 33700 "$p/p135warm.arc"
cmp "$d/another134.in" "$d/result.in"
echo 'Both final moves reproduced.'
```

For the infinite assertion and text grid, use Lean 4.19.0.

```sh
cd lean
lake build SlimSeed
lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 SlimSeed.lean
lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 "$PWD/SlimGrid.lean"
lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 --run Inventory.lean SlimSeed
lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 --run KernelAudit.lean SlimSeed
```

The build passed, followed by the trust-zero root check, the absolute
text-grid proof and an inventory of 1,223 safe declarations in 38 local
modules, including 874 theorems. The inventory found no local logical
axioms, skipped theorems or logical dependencies on skipped declarations.
The last command also replayed all 1,223 safe declarations in a fresh
kernel environment.

This board adapts [Muller's example](../../SOURCES.md#muller) under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The [first
contraction](../narrow/README.md) and [earlier square edits](../../records/README.md)
give the ancestry.
