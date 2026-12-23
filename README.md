# A 116-cell counterexample for Langton’s ant

The smallest start certified here has **116 initial black cells**.
Place one ant at $(16,-3)$ facing east on white. It reads
the last initial mark on step 9,300. After 22,401 steps it follows the
$(1,0)$ rectangular spiral forever. Lean proves that **no positive period**
can hold eventually, ruling out the standard 104-step highway.
The example gives an upper bound of 116. The global minimum remains open.

[Coordinates](rectangles/east/seed.json) · [Text grid](rectangles/east/board.txt) · [Initial board](figures/east.svg) · [Lean proof](lean/EastSeed.lean) · [Grid theorem](lean/EastGrid.lean) · [Verification transcript](rectangles/east/verification.txt)

![The 116-cell start, the comparison at step 22,401 and the spiral at step 97,761](figures/east-growth.svg)

## Verify the 116-cell result

Run these commands from the repository root with Python 3.10 or later.
The first checks 128 laps from the text grid. The second checks the
finite condition that guarantees agreement for all future laps.
The third regenerates the Lean inputs in memory and compares them with
the checked-in sources.

```sh
python3 rectangles/east/replay.py
python3 rectangles/check.py --laps 20
python3 rectangles/prove.py --check
```

Build the proof with `cd lean && lake build EastSeed`. See the
[post-build checks](rectangles/east/README.md#verification) for the
grid proof, axiom inventory and fresh kernel replay.

The root `seed.json`, `board.txt`, paper and default `lake build` describe
the [original 173-cell release](#the-original-173-cell-release). Use
[rectangles/east](rectangles/east/) for the 116-cell input.

## How the count dropped from 233 to 116

![Initial black cells across 1,170 changes. The lowest count falls from 233 through 173, 133, 127 and 126 to 116. The six boards below use the same scale.](figures/reductions.svg)

Each point represents a starting board. The blue line shows its black
cell count and the teal line tracks the lowest count reached so far.
The largest jump came when we shortened both horizontal sides of the
spiral. The new board had **263 marks**. A further 190 edits brought
the count down to **116**.

The plot follows the [first 290 edits](search/README.md) from Muller’s
board, [591 changes on the path to 133](records/README.md#how-the-search-progressed),
[two vertical contractions](rectangles/vertical.py) and the
[final reduction from 126 to 116](rectangles/east/README.md#how-the-count-fell-from-126-to-116).
Each change of donor board and each assembly of two halves counts as
one transition. Run `python3 figures/reductions.py` to redraw the figure.

## Five spiral shapes

These five certified starts illustrate five different spiral shapes.
The [suffix classification](bounds/EDGE_LEAN.md#suffix-classes-and-their-exact-costs)
proves that no two have an infinite turn suffix in common.

| Marks | Comparison step | Rectangle | $x-y$ | Proof |
|---:|---:|---:|---:|---|
| [116](rectangles/east/README.md) | 22,401 | $(1,0)$ | 1 | [EastSeed](lean/EastSeed.lean) |
| [126](rectangles/flat/README.md) | 23,405 | $(2,0)$ | 2 | [FlatSeed](lean/FlatSeed.lean) |
| [133](records/README.md) | 20,637 | $(0,0)$ | 0 | [RecordSeed](lean/RecordSeed.lean) |
| [134](rectangles/slim/README.md) | 23,044 | $(0,2)$ | −2 | [SlimSeed](lean/SlimSeed.lean) |
| [137](rectangles/narrow/README.md) | 21,040 | $(0,1)$ | −1 | [NarrowSeed](lean/NarrowSeed.lean) |

The earlier [127-cell board](rectangles/deep/README.md) reaches the same
$(1,0)$ spiral as the 116-cell board, 132 steps earlier.

## Research results

- [From 126 to 116](rectangles/east/README.md#how-the-count-fell-from-126-to-116) shortens both horizontal sides, combines parts of two trajectories and changes the starting pose. [Replay all 190 edits](rectangles/east/history.py) with `python3 rectangles/east/history.py`. The last two edits trade five extra steps for three marks and then remove a fourth mark.
- [Two more vertical contractions](search/chronology/README.md) take the 133-cell square to 127 and then 126. A change at four cells preserves all 103 crossings of the dividing line. The [independent checker](rectangles/vertical.py) replays all 94 local edits, including intermediate increases.
- [Eight edits of the flat seed](bounds/FLAT_FAMILY.md) produce 144 distinct 126-cell spirals. Two implications decide all 256 combinations. The other 112 boards enter the standard highway.
- [Replacing the startup](bounds/prefix126/README.md) with at most 150 moves cannot reduce the 126-cell example, even with an arbitrary initial pose and a join to any later offset of its infinite turn sequence.
- [All 333,501 pure deletions](bounds/delete126/README.md) of one, two or three marks from the 126-cell board lead to the standard highway at the original pose. A cheaper counterexample within three changed colors would have to remove two marks and add one.
- [Single-segment replacements](bounds/segment126/README.md) cannot improve the 126-cell board with 46 or fewer new steps, even if the removed section is arbitrarily long. The two joins keep their positions and headings.
- [Two vertical contractions](search/chronology/README.md) give a **133-cell square**. The [edit log](records/SEARCH.md) covers the 591 changes on this path and the four on the branch to [142](records/142/seed.json).
- [Three compatible edits](rectangles/slim/README.md) each save one mark after a second contraction. A [separate local solver](search/south/README.md) recovers two more while preserving 17,816 exterior reads. Seven later edits yield 134.
- [A 137-cell start](rectangles/narrow/README.md) reaches the tall spiral after shortening a square and changing the starting pose. The [92 edits](rectangles/narrow/history.jsonl) begin at a 143-cell square.
- [Rectangular spirals](rectangles/README.md) use a **145-cell wide board** and a **159-cell tall board**. [RectResults](lean/RectResults.lean) proves the infinite family and the absence of common turn suffixes between the different shapes.
- [A crossing-list splice](search/mosaic/README.md) makes a 143-cell board out of two 144-cell boards. [All 256 assignments](search/mosaic/HISTORIES.md) of their local histories have been checked. A [change to the local trajectories](search/profiles/README.md) saves another mark.
- [Shorter rectangles](bounds/FRONTIER.md) allow either axis to shrink by eight connector units. A [reduction to nine cases](bounds/PERIOD.md) and [Lean proofs](bounds/EDGE_LEAN.md) give exact costs for the whole family. At the smallest square, an immediate match needs at least 485 marks at the entrance or 475 at the cheapest phase. After $T$ preliminary steps, the sharp bound for any signed rectangle and any phase is $2N+T\ge950+32(x+y+16)$.
- [The last disagreement](bounds/RELEASE.md) distinguishes the earliest possible join from later comparison times. A [splice test](bounds/SLIDING.md) uses this to avoid repeating the same cut. In reverse search, [128 of the 129 types](bounds/FORCED.md) force a fixed string of turns independent of the two side lengths.
- [Exact minima through 96 steps](bounds/RECT_DELAY.md) reach **468 cells** at step 76 if any phase of any signed rectangle is allowed. A [longer startup with 271 cells](bounds/signed/README.md) reaches the smallest square at its entrance.
- [Row and column charges](bounds/CIRCULATION.md) constrain every finite trajectory. Combining them with isolation counts gives [bounds for sparse starts](bounds/CHARGES.md). For example, $3N+T\ge1140$ for a match to a signed rectangle with $N\le472$.
- [Moving the comparison forward](search/late/README.md) by $r$ square laps releases exactly $16r^2+488r$ terminal color constraints.
- [Zero or one initial black cell](bounds/one/README.md) always leads to the standard highway. This independent check of a known result uses 22 infinite rays and 1,607 finite placements. Lean checks the insertion argument. A separate C++ program checks the trajectories and inequalities.
- [Post-build Lean checks](VERIFICATION.md#checks-after-compilation) identify the exact text grid with the formal input and replay the proof terms in a fresh kernel environment.
- [Deletion tests](bounds/DELETIONS.md) cover all **863,097** ways to remove one, two or three initial marks from the 173-cell seed. In every case the ant eventually enters a standard 104-step highway. A useful local change may require adding marks as well.
- [Startup bounds](bounds/README.md) give the exact minimum of **731** for an immediate reference suffix and **724** when the ant may take up to 96 preliminary steps. They concern the specified infinite turn sequence.
- [A sharp bound in Lean](bounds/SHARP.md) shows that an ant with $N$ initial black cells needs $2N+T\geq1462$ to start following any exact reference suffix at time $T$. The pairs $(731,0)$ and $(730,2)$ attain equality.
- [Isolated black cells](bounds/isolation/README.md) give a Lean proof that the long-term population growth rate is at most $5/11$ for any finite initial board. A separate finite calculation gives the sharp bound $11N+4I+5T\ge8348$ for matching the original square spiral, where $I$ counts isolated initial marks.
- [Face circulations](search/FACE_HEIGHTS.md) relate changes in crossing counts, turns and black cells when a route is replaced.
- [Community comparisons](sources/README.md) reproduce the reference and the smaller inputs that motivated the search.

## The original 173-cell release

One ant starts on a white cell with **173 black cells** on the infinite square lattice. It eventually follows an expanding square spiral. Its turns have **no positive eventual period**, so it never settles into the standard 104-step highway.

[Four-page note (PDF)](paper/note.pdf) · [Coordinates](seed.json) · [Text grid](board.txt) · [Lean 4 proof](lean/) · [Search and replay](search/) · [Sources](SOURCES.md)

![The 173-cell initial board, the certified comparison at step 26,154 and the same ant twenty expanding laps later](figures/growth.svg)

The three panels use different scales. [View the initial board at full size](figures/seed.svg).

The original construction uses 60 fewer cells than [Muller’s 233-cell input](SOURCES.md#muller) and 58 fewer than [Ellwood’s 231-cell example](SOURCES.md#ellwood). The minimum remains open. These comparisons concern specific published boards.

## Verify the 173-cell result

The fast check uses Python 3.10 or later and the standard library. From the repository root, run

```sh
python3 verify.py
python3 -m unittest discover -s tests -v
python3 lean/make_input.py seed.json --check
```

The full proof builds with Lean 4.19.0 and the pinned Mathlib dependencies. With [Elan](https://github.com/leanprover/elan) installed, run

```sh
cd lean
lake build
```

The first build needs network access for dependencies. The [Lean guide](lean/README.md) describes the proof and [verification record](VERIFICATION.md) lists the expected results. The theorem [`SmallSeed.counterexample`](lean/SmallSeed/Verified.lean) proves the count and the infinite conclusion together. The formal proof includes the reference spiral theorem. [Additional checks](VERIFICATION.md#checks-after-compilation) let you verify the text grid in Lean and replay the compiled proof terms in a fresh kernel environment.

## Run the 173-cell board

In [`seed.json`](seed.json), `black` lists the black cells as integer pairs $(x,y)$. All unlisted cells are white. East increases $x$ and north increases $y$. The ant starts at $(25,7)$ facing north. At each update, turn right on white or left on black, flip the current cell and advance one unit. Time $t$ is the state after $t$ updates and before the next read.

[`board.txt`](board.txt) uses Muller’s format. The header `29 54 0` is the zero-based row, column and direction. The directions are north, east, south and west in that order. In the 67 rows of 60 characters, `X` is black and `.` is white. Row $i$ and column $j$ represent $(j-29,36-i)$. The grid only describes the initial marks. The ant moves on the entire plane.

## Why the spiral continues forever

At step 26,154 the ant has the same position and heading as [Gundersen’s 741-cell reference](https://hexagonmath.org/pdf/2612.04270v1) at step 7,848, the start of lap 3 with laps numbered from zero. Both face north at $(-14,46)$. Their boards still differ on **1,352 cells**. The key is to show that the ant will never read any of them.

Let $F_j$ be the sites read in reference lap $j$. The partner map $f$ adds 2 to each negative coordinate and subtracts 2 from every other coordinate. Gundersen’s Lemma 2 implies that $z\in F_j$ forces $f^j(z)\in F_0$. Starting with the board difference $\Delta$, form

$$
G=\bigcup_{r\geq 0}f^{3+r}(\Delta).
$$

Each coordinate eventually alternates between two values, so this closure is finite. It contains **1,701** cells and misses all **1,277** cells of $F_0$. Any future visit to $\Delta$ would give a point in that empty intersection. The two ants therefore read the same colour, turn the same way and flip the same cell at every subsequent step. Their difference set stays fixed. Gundersen’s Theorem 1 rules out every eventual period of the shared tail.

![The two boards at the comparison time and the disjoint projected closure and first-lap footprint](figures/certificate.svg)

## The first 290 edits

We used local changes that preserve the spiral while allowing the route and its duration to change. Some exterior excursions can be skipped once their last relevant read is known. The 173-cell board keeps 103 initial marks from Muller, removes 130 and adds 70. The [search notes](search/README.md) explain the geometry, the order of dependent excursions and a row and column invariant.

[See the original 233-to-173 comparison](figures/edits.svg) or [follow the full path to 116](#how-the-count-dropped-from-233-to-116).

Run `python3 search/replay.py --windows` to check all 291 boards, including the starting board. Each one has its own finite certificate.

There is a precise limit to preserving this route. **Any board with the same first 19,734 turns needs at least 173 black cells.** The turns determine the visited sites, and a first read fixes a cell’s initial colour. The last initial black cell is first read at time 19,733. [`SmallSeed.prefix_bound`](lean/SmallSeed/Verified.lean) proves this restricted lower bound. A smaller seed could take a different route.

## Credit

The construction adapts [Davi Arthur Muller’s 233-cell board](SOURCES.md#muller) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proof builds on Benjamin Gundersen’s spiral theorem and Ryo Morihara’s finite comparison method. [Sources and attribution](SOURCES.md) gives pinned versions, license notices and the scope of the comparisons.

Peiyuan-Cai set the research goal and guide the agents. OpenAI Codex agents performed the search, wrote the code and Lean extensions, and drafted the note and figures. No independent human peer review is claimed.
