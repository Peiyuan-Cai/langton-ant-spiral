# What the lower bounds cover

Each bound addresses a specific class of starting boards or trajectories. None gives the minimum over all possible finite starting boards.

- [Eight edits of the flat seed](FLAT_FAMILY.md) produce 144 distinct 126-cell spirals. Two implications decide all 256 combinations. The other 112 boards enter the standard highway.
- [Replacing the startup](prefix126/README.md) with at most 150 moves cannot reduce the 126-cell example, even with an arbitrary initial pose and a join to any later offset of its infinite turn sequence.
- [Deleting up to three of the 126 marks](delete126/README.md) gives 333,501 certified standard highways when the initial position and heading are fixed. This rules out any cheaper counterexample differing in at most two colors at that pose.
- [A single replacement in the 126-cell trajectory](segment126/README.md) cannot save any marks with at most 46 new turns. If the edit changes at most five initial cells the limit increases to 200 turns, or 580 with four cells.
- [Deletion tests](DELETIONS.md) exclude the 863,097 pure deletions of one, two or three cells from the published 173-cell seed at its fixed pose. The tests certify the standard highway in each case.
- [Direct suffixes](DIRECT.md) concern the turn sequence of Gundersen’s reference ant. If an ant must follow that sequence from a prescribed phase with **no preliminary steps**, the least initial cost over phases in lap $k$ is exactly $731+32k$. The first lap attains 731 at offsets 89 and 108.
- [A sharp tradeoff](SHARP.md) gives $2N+T\geq1462$ and at least 731 black cells at the join for **any** startup time $T$ followed by an exact reference suffix. Lean proves both inequalities and two examples attaining equality.
- [Shorter rectangles](FRONTIER.md) allow either axis to shrink by eight connector units. A [reduction to nine cases](PERIOD.md) and [Lean proofs](EDGE_LEAN.md) give exact costs for the whole family. At the smallest square, an immediate match needs at least 485 marks at the entrance or 475 at the cheapest phase. After $T$ preliminary steps, the sharp bound for any signed rectangle and any phase is $2N+T\ge950+32(x+y+16)$.
- [The last disagreement](RELEASE.md) distinguishes the earliest possible join from later comparison times. A [splice test](SLIDING.md) uses this to avoid repeating the same cut. In reverse search, [128 of the 129 types](FORCED.md) force a fixed string of turns independent of the two side lengths.
- [Exact minima through 96 steps](RECT_DELAY.md) reach **468 cells** at step 76 if any phase of any signed rectangle is allowed. A [longer startup with 271 cells](signed/README.md) reaches the smallest square at its entrance.
- [Row and column charges](CIRCULATION.md) constrain every finite trajectory. Combining them with isolation counts gives [bounds for sparse starts](CHARGES.md). For example, $3N+T\ge1140$ for a match to a signed rectangle with $N\le472$.
- [Counting isolated sites](isolation/README.md) gives $11\Delta B+4\Delta I\le5n+40$ for every interval of $n$ steps. Here $B$ is the black population and $I$ counts black cells without a black edge neighbor. Lean verifies the interval bound and sharp constant. A separate finite calculation proves $11N+4I(0)+5T\ge8348$, hence $3N+T\ge1670$, when the turn suffix matches the original spiral.
- The search below allows a **bounded startup** before following an exact suffix. The phase, position and heading at the join may vary. A long startup can make the initial population much smaller. This explains why the bounds coexist with the 173-cell example.

## The original square with startup budgets up to 96

Let $a$ be the reference turn sequence. For a budget $D$, minimize the initial black count over finite boards for which there are $0\le d\le D$ and $t\ge0$ such that the turn at every time $d+j$ equals $a(t+j)$. A rotation and translation put the new ant at the reference pose at time $t$. Both transformations preserve the rule and the black count.

| Budget $D$ | Exact minimum | One attaining delay $d$ | One reference time $t$ |
|---:|---:|---:|---:|
| 0–1 | 731 | 0 | 108 |
| 2–10 | 730 | 2 | 89 |
| 11–37 | 729 | 11 | 96 |
| 38–47 | 728 | 38 | 58 |
| 48–67 | 727 | 48 | 68 |
| 68–74 | 726 | 68 | 96 |
| 75 | 725 | 75 | 96 |
| 76–96 | 724 | 76 | 96 |

These are computer-assisted results for one target sequence. The full table uses an exhaustive reverse search and the general bounds below. At budget 96 the program visits 68,682,305,084 nodes for lap 0 and 1,375 for lap 1. The witness checker independently establishes only the upper side of the table. The search enumeration is separate from the Lean proof of nonperiodicity.

### Reproduce

The [eight attaining boards](witnesses96.jsonl) can be verified in a few seconds with Python’s standard library from the repository root.

```sh
python3 bounds/witnesses.py < bounds/witnesses96.jsonl
```

To rerun the complete search, use a C++17 compiler and compare its output byte for byte.

```sh
work=$(mktemp -d)
python3 bounds/check.py sources/gundersen741.txt
g++ -O3 -std=c++17 -Wall -Wextra -Wpedantic bounds/bounded.cpp -o "$work/bounded"
"$work/bounded" 96 > "$work/witnesses.jsonl"
python3 bounds/witnesses.py < "$work/witnesses.jsonl"
cmp "$work/witnesses.jsonl" bounds/witnesses96.jsonl
sha256sum "$work/witnesses.jsonl"
```

Budget 38 is a fast test. Budget 96 takes several minutes on one CPU. The SHA-256 of the 96-step output is `ab3a5b737c602eb62af311a614891f1a73bb55e3e02cebe65a9d5b165c838254`. Each output line gives a complete board for a new minimum. No randomness is involved.

## Why the search is finite

### Population growth

Write $R,L$ for the counts of right and left turns in any consecutive interval. Then

$$
R-3L\le 6,\qquad 2\bigl(|B_{t+d}|-|B_t|\bigr)\le d+6.
$$

Use `0` for right and `1` for left. Each of `00000`, `10001` and `0100001000010` would require the same colour on the first and last reads of the same site with no intermediate visit. Hence all three words are forbidden.

Split the word into runs of right turns separated by individual left turns. Include the two possibly empty end runs. Every length $r_i$ is at most four. No interior length is three. Consider a maximal cluster of positive lengths. Two consecutive fours inside it would give the last forbidden word if both the preceding and following lengths were positive. Thus adjacent fours can occur only at the two ends of the cluster. Between any two successive nonadjacent fours is an interior length at most two. Each such gap cancels at least one positive contribution to $\sum(r_i-3)$. The cluster contributes at most three. Each separating zero contributes minus three, so the sum over all runs is at most three. Since there are $L+1$ runs, this gives $R-3L\le6$. Each right turn adds one black cell and each left turn removes one, proving the second inequality.

In particular a seed with $n$ marks that joins the reference after $d$ moves satisfies $2n+d\ge1456$ because at least 731 marks are required at the join. This necessary condition alone is far from sufficient.

### Restrict the reference laps

[The direct-suffix calculation](DIRECT.md) gives a required population of at least $731+32k$ for every phase in lap $k$. A startup of length at most $D$ can add at most $\lfloor(D+6)/2\rfloor$ black cells. Discard a whole lap and every later lap once the resulting lower bound reaches the best zero-delay witness, 731. For $D=96$ only laps 0 and 1 need examination.

### Reverse all compatible prefixes

At a reference phase, prescribe precisely the colours at sites the reference will ever read from then on. Leave all other sites free. The least population at that moment is the number of prescribed black sites. The set of prescribed sites at the start of lap $k$ is the entire future footprint. By the visit-list identity it contains exactly the sites whose forward orbit under $f$, starting at their $k$-fold image, hits the lap-zero footprint. Iterate until the two-cycle is reached. Compute the conditions within a lap by scanning the reference path in reverse.

Given a current position $p$ and heading $h$, the preceding site must be $p-e_h$. If its current colour is prescribed then the preceding colour is its complement, which also fixes the previous heading. If its colour is free, either preceding colour is possible. In both cases set that site to the preceding colour. All other entries stay unchanged. Induction proves that these partial boards describe all valid predecessors. When stopping, set every remaining free site white.

If $t>0$ and the preceding site is already prescribed, the first reverse move is exactly the preceding reference move. This case is included at phase $t-1$ with a shorter delay. The enumeration keeps phase zero explicitly.

### Pruning and range

[The C++ program](bounded.cpp) uses the three forbidden words as a finite automaton. They are palindromes, so they also apply to reverse reads. For state $s$ at depth $d$ let $b_d$ be the smallest population already found with budget $d$. Define the threshold recursively, retaining only allowed transitions.

$$
H(d,s)=\max\left(\{b_d\}\cup
\{H(d+1,\delta(s,c))+1-2c:c\text{ allowed},\ d<D\}\right).
$$

A backward white read lowers the prescribed population by at most one. A backward black read raises it by one. Therefore a node with cost at least $H(d,s)$ cannot improve any budget, even if all later choices allowed by the automaton were realizable. The program recomputes thresholds when it improves a witness.

The code supports $D\le128$. Across the at most three relevant laps, the reference reads and all possible initial marks of the reference states lie within $[-56,56]^2$. Reverse motion alternates horizontal and vertical steps, so no coordinate can change by more than 64. This fits the array $[-128,127]^2$. Outside it the reference has no black marks at the selected phases and no searched predecessor can visit. Setting all unrepresented cells white is sufficient. There is no periodic boundary.

For each witness, [witnesses.py](witnesses.py) checks its pose at the stated delay, the entire remainder of the current lap, and the closure for all subsequent laps in unrestricted integer coordinates.
