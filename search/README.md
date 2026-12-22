# Reproducing the reduction

The optimizer only looks for candidates. The [verifier](../verify.py) and [Lean project](../lean/) establish the result without trusting the optimizer, its search space or the order of the edits. Run the commands here from the repository root.

## Replay all 290 edits

```sh
python3 search/replay.py --windows
```

This starts with [Muller’s 233-cell input](../SOURCES.md#muller). For each line of [`history.jsonl`](history.jsonl), remove the cells in `remove`, insert those in `add` and check the population `count`. The field `steps` is the new time at which to compare with lap 3 of the reference. Every board starts at $(25,7)$ facing north.

The optional `--windows` check compares the two complete lists of exterior reads before and after each edit. An event records the site, outgoing heading and colour read. The inclusive rectangle `rect` has coordinates `[xmin, ymin, xmax, ymax]`. It encloses the changes in the initial state and the differing parts of the trajectories. These rectangles were reconstructed from the two runs. They can be larger than the search patches because an exterior excursion can change as well. The check also compares the alternating sums described below.

| Population change | −3 | −2 | −1 | 0 | +1 | +2 |
|---|---:|---:|---:|---:|---:|---:|
| Edits | 2 | 21 | 105 | 78 | 75 | 9 |

There are 128 decreases, 78 ties and 84 increases. All 291 boards pass the same infinite-tail test. Add `--verbose` to see each count and delay.

### An example that saves two cells

Edit 201 goes from 198 to 196. It removes $(-18,27),(-17,26),(-17,30),(-15,26)$ and inserts $(-18,28),(-17,27)$. The comparison time drops by **996 steps**, from 27,302 to 26,306. Outside $[-20,14]\times[12,34]$ the entire ordered list of reads is unchanged. Fixing the duration of the replacement would rule out this move.

## Searching for a different route

The current [C++20 implementation](search.cpp) reproduces the last 93 edits from the 197-cell intermediate board. The earlier searches used several versions of the window method and combined edits in different parts of the board. The deterministic log above covers the full reduction.

1. Simulate to a chosen lap boundary. Mark the sites that can affect the future by iterating the partner map. A valid replacement must reach the reference pose with the required colours on these sites.
2. Select an editable region around an initial mark. The region can be a rectangle, diamond, ellipse or diagonal strip. Record the poses at entries and exits of a surrounding rectangle. Branch on an editable cell’s initial colour only at its first read. Later reads alternate.
3. Split the outside motion into segments. For each site, put a directed edge from each segment reading it to the next segment reading it. The final segment, segments touching a future-sensitive site and all their predecessors must be retained. Outside segments with no remaining obligations can be replaced. A retained segment can be taken when the ant reaches its entry pose and all its predecessors have run.
4. Let the ant use an unprotected exterior cell after its last retained read. The new route may be shorter or longer. Check the colours at the comparison time. Keep alternative seeds at the same and slightly higher cost so that several edits can cooperate.
5. Replay each new best board from scratch. The search is bounded and uses randomized choices and hashes. Missed improvements are possible. The independent certificates use exact values.

### Rerun the final search

```sh
work=$(mktemp -d)
python3 search/boards.py --prepare "$work"
g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic search/search.cpp -o "$work/search"
"$work/search" "$work/741.in" "$work/197.in" 3 "$work/run" 15900 1721 4 56000 > "$work/run.log"
cmp "$work/run173.in" "$work/173.in"
python3 search/boards.py --convert "$work/run173.in" > "$work/candidate.json"
python3 verify.py "$work/candidate.json"
```

With GCC 14.2.0 and libstdc++ on x86-64 Linux the run reached the published board at iteration 15,562, counting from zero. The arguments after the two input files are the lap, output prefix, iteration count, random seed, population slack and per-patch node budget. The search can take several minutes. The `.in` files contain `steps x y heading count` followed by one black cell per line. The `.hist` files record ancestors in reverse order using internal cell indices.

The optimizer uses a finite working area for the transient. It can stop or miss a solution at the boundary. It never assumes a periodic grid. For a new experiment use `173.in` as the initial seed and a fresh output prefix. The independent Python verifier uses unrestricted integer coordinates.

## A check on rows and columns

Consider two finite routes with identical initial poses and identical final poses, allowing different durations and initial boards. For each route let $d(x,y)$ be the final indicator of black minus the initial indicator. The following quantities agree modulo four between the two routes, separately for every row and every column.

$$
R_y=\sum_x(-1)^x d(x,y),\qquad C_x=\sum_y(-1)^y d(x,y).
$$

To prove the row statement, give a right turn weight $+1$ and a left turn weight $-1$. The sum at a site is exactly $d$. Group turns in pairs entering vertically, moving horizontally, then leaving vertically. If necessary prepend or append the same formal turn to both paths so the pairing works at the endpoints. The extra weighted contributions cancel.

Let $a,b,c\in\{-1,1\}$ be the signs of these three directions, with north and east positive. The two turn weights are $ab$ and $-bc$. The horizontal step changes the parity of $x$, so the row contribution is $(-1)^x b(a+c)$. This is $2$ modulo four when $a=c$ and zero otherwise. The first case is precisely a crossing of the row between successive vertical edge midpoints. The parity of crossings is determined by the two endpoint midpoints. Exchanging axes proves the column statement.

A nonzero difference of the two net change fields must therefore have at least four sites. A row or column with just one nonzero entry would contribute $\pm1$ or $\pm2$ modulo four. If there are exactly four sites, they form a rectangle. This invariant checks a proposed replacement. It alone cannot prove the route realizable or the seed minimal.
