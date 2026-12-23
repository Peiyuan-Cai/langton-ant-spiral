# A 127-cell start for the wide spiral

[Coordinates](seed.json) · [Text grid](board.txt) · [Initial board](../../figures/deep.svg) · [Lean theorem](../../lean/DeepSeed.lean)

Start at $(18,-1)$ facing east on a white cell. All 127 marks are read
by step 9,994. The ant reaches the entrance of $(-2,-3)$ at step 15,381.
The next three laps take 2,168, 2,296 and 2,424 steps. The proof compares
with $(1,0)$ at step **22,269**. At that time the ant is at $(-10,40)$
facing north. The [earliest agreement](../../bounds/RELEASE.md) with a
signed spiral starts at step 14,286, at offset 7,825 of $(-7,-8)$.

![Initial board, proof checkpoint and later expansion](../../figures/deep-growth.svg)

Of the 2,026 black cells at comparison, 757 belong to the rectangular
reference. Projecting the 1,269 differences gives 1,220 sites.
Their closure has 1,676 sites and misses the entire first lap of
Gundersen's square. The [permanent agreement proof](../../RECTANGULAR.md)
also applies to the [145-cell wide board](../README.md).
These two trajectories have a common infinite turn suffix.

## Third vertical contraction

Take the [133-cell square](../../records/133/seed.json) at its
$(-2,-2)$ checkpoint. Keep the boundary between columns $-2$ and $-1$.
Two paths through shifted copies of the recorded moves produce a west
half with 62 black cells and an east half with 110. Each has 45 excursions.
The halves shorten the walk by 404 and 832 steps, respectively. Their
union reaches $(-2,-3)$ in 14,809 steps.

The [45 local edits](../../search/chronology/third_reductions.txt) keep
the initial pose fixed. The last removes $(13,4)$ and $(13,7)$. A further
[change of donor and contraction](../flat/README.md) gives 126.

## Independent checks

Run these commands from the repository root. The Python code uses
the standard library.

```sh
python3 rectangles/check.py --laps 20
python3 rectangles/vertical.py
python3 rectangles/prove.py --check
python3 bounds/rect_release.py --seed rectangles/deep/seed.json
python3 -m unittest discover -s tests -v
```

The [chronological search](../../search/chronology/README.md) includes
separate commands for reconstructing the crossing lists and generating
the same two half-boards in C++. The [independent replay](../vertical.py)
combines the stored halves and verifies the projection guard for every
intermediate board using the original reference grid.

```sh
cd lean
lake build DeepSeed
lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 "$PWD/DeepSeed.lean"
lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 "$PWD/DeepGrid.lean"
lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 --run Inventory.lean DeepSeed
lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 --run KernelAudit.lean DeepSeed
```

After building we rechecked the theorem, the [text grid](../../lean/DeepGrid.lean)
and the declaration inventory. The inventory covers **1,219 safe declarations**,
including 872 theorems, from 38 local modules. It reports no local logical
axiom, skipped theorem or dependency on a skipped declaration. The final
command also passed. It replayed all 1,219 safe declarations in a fresh
kernel environment, including the eight target theorems.
See the [verification notes](../../VERIFICATION.md#checks-after-compilation).

The board adapts [Muller's example](../../SOURCES.md#muller) under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The path
through the [133-mark square](../../records/README.md) identifies the
earlier changes.
