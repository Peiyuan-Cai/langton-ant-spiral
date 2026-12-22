# Recombining donor strips with ordered crossing lists

The input donors are verified finite ant walks with a common initial pose, a common terminal pose and a common set of required final colors. Their initial boards and durations may differ. This search can select parts from many donors in one step. It finds the minimum dark count among selections that preserve each chosen part's local history and agree on boundary crossings, subject to the hash check below.

## Two 144-cell boards produce a 143-cell board

Two 144-cell donors both start at $(19,1)$ facing north. They join the original 741-cell reference at $(-8,40)$ facing north. The [first donor](../../records/144/seed.json) takes 21,102 steps. The alternate takes 20,914.

Cut between rows 10 and 11. The two walks have the same ordered list of **129 crossings**. Take the lower half from the alternate board and the upper half from the first donor.

| Region | Donor | Marks | Departures |
| --- | --- | ---: | ---: |
| $y<11$ | Alternate 144 | 98 | 13,036 |
| $y\ge 11$ | First donor | 45 | 8,394 |
| Combined | | **143** | **21,430** |

The new board has 2,059 black cells at the join. Its 1,318 differences from the reference have a forward closure of 2,092 sites, disjoint from the reference's first-lap footprint. All initial marks have been read by step 16,178. Matching the full crossing sequence explains why these two halves fit together.

![Two 144-cell boards and the splice with 143 marks](../../figures/crossing.svg)

### Reproduce the splice

Run this block from the repository root. The only required exported boards are `145.in` and `144.in`. The script reconstructs the alternate 144 from 13 toggles of the 145-cell parent. It also compares all crossing and departure words directly, without hashing. The C++ program independently minimizes over horizontal strips and replays the winning board.

```sh
mosaic=search/mosaic
d=$(mktemp -d)
python3 -B records/check.py --export "$d/records"
python3 -B "$mosaic/fusion.py" "$d/records" "$d"
g++ -std=c++20 -O3 -Wall -Wextra -pedantic "$mosaic/atlas.cpp" -o "$d/atlas"
"$d/atlas" sources/gundersen741.txt "$d/records/144.in" 0 "$d/best" 1 1 "$d/two.arc"
cmp "$d/joined143.in" "$d/best143.in"
python3 -B verify.py "$d/best143.json"
```

Compare the exported 143-cell board with `cmp "$d/records/143.in" "$d/best143.in"`. It does not enter either construction. The text file SHA-256 is `18f613029348bf0da482fc754f578c690884e126301214a6bfa586e626ea96ee`. The canonical board digest from the verifier is `c92e5d75b8bb08b6e5b2b3a2b04c97263e0e5eb2304e2275556fcaf15388d181`. The horizontal-strip graph for the two inputs has 299 states and 300 transitions.

[The arbitrary-interface calculation](HISTORIES.md) also checks every possible selection of one complete local history per cell from these two donors. The 256 assignments yield two minimum boards. Both have 143 marks.

## Splicing lemma

Choose any subset of cells $S$. For a finite walk, record the ordered list of **directed steps** with exactly one endpoint in $S$. Each record gives the source cell and outgoing direction of the step. Repeated steps are listed separately. The elapsed times between records can differ between walks.

Suppose donors $A,B$ have the same list. Use the initial colors from $A$ on $S$ and from $B$ elsewhere. This new walk follows all visits in $S$ exactly as in $A$ and all other visits exactly as in $B$, retaining their order on each side.

To see this, start on the side containing the common initial pose. Until the next crossing the ant sees precisely the chosen donor's colors there. The recorded crossing gives the same landing pose in both walks. On the newly entered side, all previous visits were also those of the chosen donor, so its next segment is forced. Induct over the crossing list, including the final segment. The common terminal pose is attained, and each cell has its chosen donor's final color. The duration is the sum of the numbers of departures attributed to the two sides.

## Nested cuts and dynamic programming

Let $S_i$ be nested sets from the empty set to the full work area. A strip consists of $S_{i+1}$ minus $S_i$. At boundary $i$ form one vertex for each distinct ordered crossing list of $S_i$. A donor contributes a directed edge from its list at $i$ to its list at $i+1$. The edge cost is the number of initial dark cells of this donor in the strip.

Any path through the resulting layered graph gives a valid walk. Starting with its first donor, replace the outside of $S_i$ by the next donor's outside. The splicing lemma applies because the lists at $i$ agree. Earlier choices inside $S_i$ cannot affect the crossing list of any later boundary. Indeed the departures outside $S_i$ follow the new donor exactly. Any crossing of a later boundary whose departure is inside $S_i$ is also a recorded crossing of $S_i$, with its exact position in the outside sequence preserved. This proves the induction.

The price of a path is exactly the new initial population since the strips partition the cells. Parallel edges with the same endpoints need only their cheapest representative. A shortest path is computed by a forward sweep.

The implementation uses integer potentials $g$ and $S_i=\{p:g(p)<i\}$. The cuts supplied here are 1-Lipschitz, so any step crosses at most one boundary per potential. For horizontal and vertical cuts, the strips have width one.

| Axis | Potential before a constant offset |
| --- | --- |
| 0, 1 | $x$, $y$ |
| 2, 3 | $x+y$, $x-y$ |
| 4, 5 | $\lvert x\rvert+\lvert y\rvert$, $\max(\lvert x\rvert,\lvert y\rvert)$ |
| 6, 7 | $x+\lvert y\rvert$, $x-\lvert y\rvert$ |
| 8, 9 | $y+\lvert x\rvert$, $y-\lvert x\rvert$ |
| 10–107 | Chessboard and Manhattan distances to centers on an $8$-spaced $7\times7$ grid |

### Exactness of the bound

The dynamic program uses a 64-bit rolling key for crossing lists. If two unequal lists share a key, this merges graph vertices and permits more paths. Keeping only the cheapest edge per ordered pair of merged vertices also cannot increase the minimum above the exact graph minimum. Consequently a failure to beat the baseline proves that these donors and cuts cannot beat it, independently of hash collisions. An improvement is accepted only after exact, unhashed comparison of all joins and a fresh simulation of the entire hybrid. A mismatch aborts the program.

This is a bound on a particular family of recombinations. It leaves open other trajectories, other cuts and other donors.

## Three-way positive control

The supplied board `w146.in` starts north at $(21,1)$ and runs for 22,534 steps to $(-10,40)$ facing north. Its SHA-256 is `d381414653f29c67f34dc0c8dd8cf959410d1aa39ece589ff72fa76bd928f4b5`. The rectangular comparison uses $(k_x,k_y)=(1,0)$, encoded as 100. Reference colors and the future read set are projected by one horizontal application of the coordinate partner and no vertical application. The recombination argument assumes only that this terminal test has been specified. Its application to the expanding spiral also uses the rectangular reference theorem.

Run the following from this directory.

```sh
ref=../../sources/gundersen741.txt
d=$(mktemp -d)
g++ -std=c++20 -O3 -Wall -Wextra -pedantic atlas.cpp -o "$d/atlas"
python3 -B controls.py w146.in "$d"
"$d/atlas" "$ref" "$d/control0.in" 100 "$d/result" 0 1 "$d/control.arc"
cmp "$d/result146.in" w146.in
```

The three input donors each have 148 initial marks. Start with the common 146, then add two of $(-31,-24)$, $(0,-18)$ and $(38,31)$, omitting a different site on each board. The donor delays are 22,522, 22,522 and 22,526. Every pair has an extra mark in common, so any selection using just two donors costs at least 147. All three donors together recover the exact 146-cell board in 22,534 steps. The horizontal-coordinate graph has 261 states and 263 transitions. This control demonstrates a genuine three-way recombination.

For other runs use `atlas reference.txt seed.in lap prefix firstAxis count [archives ...]`. Each archive row starts with an ID, population and comparison time, followed by optional numeric metadata, the number of changed cells and their IDs. Each changed cell is toggled relative to the seed, with ID $x+64+128(y+64)$. For this archive parser all trailing cell IDs must exceed 256. All donors are replayed before use. Unread and unrestricted initial marks are removed. The small example generator uses only the Python standard library. The program writes each new best as `.in` and JSON, with a `.witness` listing the contributing boards and boundaries.
