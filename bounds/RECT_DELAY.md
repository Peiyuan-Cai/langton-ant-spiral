# Exact bounded startups in the signed four-corner grammar

Consider all pairs $x,y\ge-8$ in the [signed grammar](FRONTIER.md).
Choose any phase in one of those laps, an arbitrary starting pose and
a finite initial board. Let $N(D)$ be the smallest initial population
for which the ant, after at most $D$ preliminary moves, follows the
specified infinite turn suffix.

| Budget $D$ | $N(D)$ | Witness delay | Phase in $W(-8,-8)$ |
|---:|---:|---:|---:|
| 0–1 | 475 | 0 | 89 |
| 2–10 | 474 | 2 | 89 |
| 11–37 | 473 | 11 | 96 |
| 38–47 | 472 | 38 | 58 |
| 48–67 | 471 | 48 | 68 |
| 68–74 | 470 | 68 | 96 |
| 75 | 469 | 75 | 96 |
| 76–96 | 468 | 76 | 96 |

These are exact results of finite enumeration combined with the signed
frontier proof. The enumeration has its own independent witness replay.
The global minimum over unbounded delays or more general spiral grammars
remains open.

## Reproducing the enumeration

From the repository root, use Python 3.10 or later and a C++17 compiler.

```sh
work=$(mktemp -d)
g++ -O3 -std=c++17 -Wall -Wextra -Wpedantic bounds/rect_delay.cpp -o "$work/rect_delay"
python3 bounds/rect_delay.py --solver "$work/rect_delay" --budget 96 --examples "$work/witnesses"
```

The complete search at budget 96 visits 65,927,774,807 nodes over six
lap choices. Of these, 65,911,085,633 belong to the pair $(-8,-8)$.
The run took about 12 minutes of CPU time on one core.

The Python driver prints the startup turns of each record. The JSON
files point to a later, separately verified regular lap boundary, so
their `steps` field is larger than the startup delay in this table. A
quick check with `--budget 38` verifies the first four rows up to budget 38.

## Why only six laps can matter

At the entrance or any later phase of $W(x,y)$, the signed bound gives

$$2N+T\ \ge\ 950+32s,\qquad s=(x+8)+(y+8).$$

There is already a 475-cell witness with zero delay. To improve it with
$T\le D$, we need $950+32s\le 948+D$. For $D\le96$ this leaves $s\le2$,
or at most six signed pairs. All later laps themselves appear among the
pairs covered by this bound. For $D\le64$, only three pairs can matter.

## Partial boards and reverse steps

The future footprint at a nonnegative checkpoint $(u,v)$ consists of
precisely the sites whose projected image $Q_{u,v}$ hits the base footprint
after zero or more applications of $f$. Following the image down to the
central two-cycle decides this test. Mark each of those sites with its
required color, and leave the other sites free. Sweep backward through
the known intervening signed laps to the end of the chosen lap. This
gives the initial search mask. Only a finite square needs to be stored.
It contains all prescribed turns, terminal black marks and the entire
distance-$D$ neighborhood of every potential synchronization pose.
The solver checks that every possible predecessor stays in the square.

For a pose with heading $h$, the previous site is one step behind it.
A prescribed black site forces a previous R and becomes white. A
prescribed white site forces a previous L and becomes black. At a free
site both choices are possible. In that case the predecessor color is
newly prescribed and the population increases by zero or one. These
choices account for every predecessor by induction. Stopping at a node
and taking every still-free site white realizes its minimum cost.

At a positive phase, if the previous site is already prescribed, the
preceding turn must be the preceding reference turn. A search beginning
there with a delay one step shorter already covers every such path.
Phase zero is retained explicitly. This pruning does not remove the
known immediate minimum, which initializes all budget entries.

## A finite automaton for pruning

The three forbidden words in [the original startup proof](SHARP.md)
are palindromes, so they remain forbidden when reading in reverse order.
Python builds the 20-state automaton of proper prefixes. Its state after
a word records the longest suffix that is a proper prefix of an excluded
word. While scanning the chosen lap backward, the solver retains this
state to start each search.

Let $b_d$ be the best population already attained with delay at most $d$.
At search depth $d$, in automaton state $s$, set

$$H(d,s)=\max\left(\{b_d\}\cup
 \{H(d+1,s')+g(a):s\xrightarrow{a}s',\ d<D\}\right),$$

where $g(R)=1$ and $g(L)=-1$. The current population can fall by at
most $g(a)$ when undoing the letter $a$. Reverse induction therefore
shows that a node with population at least $H(d,s)$ cannot strictly
improve any budget. The solver recomputes the thresholds after each
improvement. It uses no randomized choices, heuristic cutoffs or time limits.

As a final check, the Python driver reconstructs each witness from its
phase and startup word. It replays all turns forward, verifies that every
initially black site is read, and checks the closed guard at a regular
checkpoint. Those checks certify existence independently of the C++
search. The exhaustive lower side and signed extension are separate
from the Lean proof for nonnegative offsets.
