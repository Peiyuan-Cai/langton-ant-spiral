# Exact bounds for replacing one segment of a spiral trajectory

This experiment fixes the 126-cell seed in `ce126.in`, with the ant at $(18,-3)$ facing east. A *splice* keeps the old motion before time $a$, takes an arbitrary new walk of $d$ steps, and resumes the old infinite motion from time $b\ge a$. Both joins preserve position and heading in the original coordinate system. Every unchanged step must have the same read cell and turn as before. Times count completed steps, beginning at zero.

The removed segment can have **any length**. The cases $a=b$ and $d=0$ allow insertions and deletions. Initial colors may change anywhere on the lattice, including cells first read long after the splice.

| New steps $d$ | Maximum cells differing initially | Search nodes | Cheaper seeds |
|---:|---:|---:|---:|
| 46 | unrestricted | 109,955,945 | 0 |
| 200 | 5 | 362,338,055 | 0 |
| 580 | 4 | 305,681,844 | 0 |

These are local exhaustive computations in C++. They do not establish global optimality. They leave open longer replacements, multiple interacting replacements, different placements or rotations of the suffix and other infinite trajectories. The C++ enumeration itself has no Lean proof.

## Reproduction

Run the following in this directory. Use a C++20 compiler and Python 3. The last argument of each search is a filename prefix for any improvements.

```sh
work=$(mktemp -d)
ref=../../sources/gundersen741.txt
sha256sum "$ref" ce126.in
g++ -std=c++20 -O3 -march=native splice_bound.cpp -o "$work/splice"
g++ -std=c++20 -O3 -march=native sparse_bound.cpp -o "$work/sparse"
python3 -B selftest.py "$work/splice" "$ref"
python3 -B selftest.py "$work/sparse" "$ref" --sparse
"$work/splice" "$ref" ce126.in 2 0 46 "$work/hit"
"$work/sparse" "$ref" ce126.in 2 0 200 5 2 "$work/hit"
"$work/sparse" "$ref" ce126.in 2 0 580 4 1 "$work/hit"
```

Expected file hashes, in order, are

```text
8053e8e55dda5f9c6781414412221ec6cb0046895592ff77f201f7e72bddaa28
8a44d1f8c9f527742f1c260a5fb5f0639be5a8dd84dce5b37723ec245950287b
```

The first line of `ce126.in` gives the verification time $T$, initial $x,y$, heading ($0,1,2,3$ for north, east, south, west) and number of initial dark cells. Each remaining row gives one dark cell. The canonical board digest using the rectangular checker is `e8bade225ae9d8ea0892a07495caef97543383b81680e4eaec56da1cb9e3de51`. The checkpoint is the start of the $(2,0)$ rectangular lap at $T=23405$, with the ant at $(-12,40)$ facing north. This is 9,184 steps after the signed comparison used during the search.

The file `results.json` records the counts and finite cutoffs. The underlying rectangular projection theorem is `history_project` in `lean/RectXY/Geometry.lean`.

The ordinary solver takes two rectangular indices and a new-step budget $K$. The sparse solver also takes a limit $h$ on modified initial colors first read during the normalized replacement, and a limit $u$ on those modifications from white to black. Both allow optional final arguments `begin end` to restrict $a$ to a half-open range. The output then says `PARTIAL`. Only full runs are used in the table.

The controls add one black cell to the baseline and check its recovery by three independently specified repairs. They include a $4\to0$ deletion, a $0\to4$ insertion and a $29\to17$ substitution. These tests deliberately use partial runs to isolate the intended cuts. Each solver also replays every reported improvement through the checkpoint and checks all future requirements.

## How infinitely many cut times become finite

### Normalize the changed segment

Any cheaper input has a first turn different from the old one. Every original black cell has been read by step 9390, so the first differing turn has index $a\le9389$. Otherwise all initial dark cells would be forced. The cell at $a$ must be previously unread, since later reads alternate.

Advance the left cut through identical turns while both changed pieces are nonempty. If one becomes empty before the first discrepancy, slide both endpoints forward in lockstep while keeping the remaining piece's length fixed. At each slide the identical first turn extends the common prefix, and the already identical suffix guarantees the new end poses agree. This gives a splice starting at the first discrepancy without increasing $d$.

Next remove matching final turns from both pieces as long as both are nonempty. A final pose and a turn uniquely determine the preceding pose, so the shortened suffix join is valid. For a splice still having two nonempty pieces, the last two turns differ at the same site $q$, immediately behind the common final head. They leave opposite colors. Consequently the common future can never visit $q$. The old index $b-1$ must be the **last visit** to $q$.

### Exclude late joins

Let $F_0$ be the first square reference footprint, and let $s(u)$ add two to negative values and subtract two from all other values. Write $P_{x,y}(u,v)=(s^x(u),s^y(v))$ and $f=P_{1,1}$. The rectangular projection identity gives the exact read set of the lap $(2+i,i)$ as $P_{2+i,i}^{-1}(F_0)$. Thus a cell $p$ can be read at or after $T$ exactly when some iterate of $f$ sends $P_{2,0}(p)$ into $F_0$. Both coordinates eventually enter $[-2,1]$, where $f^2$ is the identity. At the comparison point, all active colors must equal those in the original reference at their projected coordinates. Each solver checks the baseline against this condition.

The minimum $L^\infty$ radius in $F_0$ is 23. An inverse image of a coordinate of magnitude at least 23 increases its magnitude by two. Thus lap $(2+i,i)$ has minimum radius at least $23+2i$. All possible left-cut positions have radius at most 34. Moves alternate axes, so the new endpoint has radius at most $34+\lceil K/2\rceil$. If $b\ge T$, the old pose at $b$ must belong to a lap with

$$
i\le \left\lfloor\frac{34+\lceil K/2\rceil-23}{2}\right\rfloor.
$$

Scan the reference through one extra lap beyond this bound. For each candidate $b\ge T$ count cells whose first old read at or after $b$ within that scan is dark, **and** whose first old read from time zero is at least 9389. Such cells were absent from every allowable fixed prefix. Reverse scanning updates this tally one cell at a time. The minimum is 759. Counting only reads seen within the scan gives a safe lower bound.

Each counted cell needs a black initial mark unless the replacement visits it. The ordinary solver subtracts $K$ from the tally. The sparse solver uses the additional observation that every counted cell visited by the replacement must end with a right turn there, since the cell must be left black. The estimate $R-3L\le6$ from `Suffix.Growth.turn_bound` in `lean/Suffix/Growth.lean` gives

$$R\le\left\lfloor\frac{3K+6}{4}\right\rfloor.$$

At $K=580$ this is 436, so at least $759-436=323$ dark cells would still be required. Either estimate as used by its respective solver excludes all $b\ge T$. Continuing the same reverse count before $T$ safely excludes additional suffix cuts. The programs abort if the late-join test fails.

## Ordinary search

For fixed cuts keep two partial color maps. A left entry stores the color after the processed prefix and the initial color inferred from its first read. A right entry stores the required color before the processed suffix, as determined by its first read or by a future reference requirement. Missing entries remain unconstrained.

* A **conflict** is a site with two different known entries. The unresolved walk must visit it at least once.
* The current **cost** is the number of known initial dark cells on the left, plus right-hand dark requirements still unknown to the left. Only a visit to such a right-only dark site can lower this cost, by at most one. Those sites are disjoint from conflicts.
* With $r$ unresolved steps and a target cost $C$, prune if the number of conflicts plus $\max(0,\mathrm{cost}-C)$ exceeds $r$.

Search extends the left or the right frontier. A known color forces the turn. An unknown color permits both choices. On a reverse move, the site is one cell behind the current head and the pre-visit bit is the complement of its required post-visit bit. Reaching equal poses with no conflicts suffices, even if some budget remains. The current cost is then attainable by taking all other initially free sites white.

The lengths of all walks between two fixed poses are equal modulo four. Heading fixes length parity. Horizontal displacement fixes the parity of the number of horizontal moves, which changes whenever two more alternating steps are added. The solver rounds the budget down accordingly. It handles pure deletions separately, forces the first differing turn for nonempty new pieces, and uses the last-visit condition when both pieces are nonempty.

For a nonempty unresolved walk let $P$ be its starting site and $Q$ the site immediately before its endpoint. The first $r-1$ moves allow at most $H$ horizontal and $V$ vertical moves, determined by the incoming axis. Every visited site $z$ satisfies

$$|z_x-P_x|+|z_x-Q_x|\le H,\qquad |z_y-P_y|+|z_y-Q_y|\le V.$$

The resulting box must contain every conflict and sufficiently many right-only dark sites to attain $C$. The program tests the latter by bit masks.

## Sparse search

Instead of fixing both cuts, grow one replacement forward from each normalized first divergence. When visiting an unseen site, allow the original initial bit or pay one edit to use the opposite bit. A white-to-black edit also spends one addition. Previously read sites are deterministic.

At every new step ending at a head $H$ after reading $q$, exactly two nonempty-piece cases need checking.

* For an insertion, the endpoint must equal the pose at $a$.
* For a mixed splice, the last-visit argument determines the only possible $b$, namely $1+\operatorname{last}(q)$. Check the endpoint, opposite final turns and absence of future reads at $q$.

Pure deletions are separately tested at all matching old poses. For every potential join, masked comparisons test all previously seen sites with future requirements. Unseen sites are freely assigned to minimize initial cost. Cells outside the old finite footprint were initially white. The solver separately counts discrepancies on such cells required by the infinite future.

Every cheaper seed with at most $h$ initial differences has at most $\lfloor(h-1)/2\rfloor$ additions, because it must remove more black cells than it adds. Its normalized replacement therefore appears in the corresponding search. The optimization of unseen sites can produce a better result outside those edit limits, which only strengthens a negative result.

## Several interacting changes

Here is a restriction on attempts to evade the bound by splitting a change into smaller edits. Consider a finite collection of disjoint splices preserving the same intervening physical paths. At each site, split time into gaps separated by visits on the unchanged paths. Two changed pieces are linked if they read the same site in the same gap, counting reads of either their old or their replacement versions. Form connected components using these links.

Applying any subset of whole components to the old path is feasible. At each unchanged read the required pre- and post-colors are fixed. Inside a gap, all changed visits belong to one component, so that gap follows either the feasible old history or the feasible new history. Endpoint poses agree for each piece. The minimum initial cost is additive relative to the original cost, since only the gap before a site's first unchanged read can change its initial charge. This also covers sites with no unchanged read.

Hence a profitable collection with every replacement at most 46 steps must contain a profitable component with at least two linked pieces. The final-turn argument generalizes in a limited way. For a mixed piece with differing last turns, the old last read of its closing site must be the final read **before the next changed piece starts**. Otherwise the first intervening fixed read would see opposite colors. Once the next start is fixed, this again gives a unique possible right cut from the closing site.
