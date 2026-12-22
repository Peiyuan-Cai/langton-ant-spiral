# Prefix replacement with arbitrary initial pose

Let $A$ be the run from the 126-cell seed [ce126.in](../segment126/ce126.in).
Write $w_A(i)$ for its turn at step $i$, starting from zero.
The finite search excludes every finite seed $B$ with at most 125 black
cells and every pair of integers $0\le d\le150$, $b\ge0$ satisfying

$$w_B(d+i)=w_A(b+i)\qquad\text{for every } i\ge0.$$

The old cut $b$ has no length limit. The new ant may start at any
position and heading. Its board may differ at arbitrarily many sites,
subject to the population bound. A translation and a quarter-turn
rotation can align the two poses at the join without changing the
turns or the number of black cells. The computation therefore also
covers all rigid placements preserving orientation.

This is a **conditional bound on startup time**. Cheaper starts could
take longer to synchronize or follow other trajectories. The C++ search
has no Lean proof. The late-time and growth bounds used in its proof
of coverage are available in Lean.

## Reproduce

Run these commands in this directory.

```sh
work=$(mktemp -d)
g++ -std=c++20 -O3 -march=native prefix.cpp -o "$work/prefix126"
ref=../../sources/gundersen741.txt
seed=../segment126/ce126.in
python3 -B selftest.py "$work/prefix126" "$ref" "$seed"
"$work/prefix126" "$ref" "$seed" 140 "$work/cheaper.in"
"$work/prefix126" "$ref" "$seed" 150 "$work/cheaper.in"
```

The executable writes the indicated file only when it finds and
independently replays an improvement. The following counts use the
supplied 126-cell seed. There are no randomized choices, node budgets
or time cutoffs.

| Maximum new steps | Cost-eligible positive old cuts | Last eligible cut | Final mismatches tried | Recursive calls |
|---:|---:|---:|---:|---:|
| 120 | 762 | 776 | 95 | 27,874,434 |
| 140 | 849 | 858 | 99 | 1,208,134,201 |
| 146 | 872 | 877 | 99 | 3,891,630,732 |
| 150 | 882 | 895 | 99 | 8,465,387,878 |

Full counters and input hashes are in [results.json](results.json).
Each row has zero improvements. Over all strictly positive old cuts
the smallest number of black cells immediately required is 127.

## Why the search covers every old cut

At $T=23405$ the old trajectory enters the regular rectangular lap
$(2,0)$ at $(-12,40)$ facing north. Its natural parameters are
$(u,v)=(10,8)$. By [`startup_sharp`](../../lean/RectXYEdge.lean), a seed
with $N$ black cells matching any phase from that point on must have
$2N+d\ge950+32(u+v)=1526$. For $N\le125$ this requires at least 1,276
startup steps. This excludes every $b\ge T$ simultaneously.

For $b<T$ keep a partial map specifying the color at each cell's
first read by the infinite old suffix. Each required black cell costs
one. Assigning every other site white attains this immediate cost.
The map at $T$ follows from [rectangular projection](../../lean/RectXY/Geometry.lean).
Let $s(z)=z+2$ for $z<0$, and $s(z)=z-2$ otherwise. A cell $(x,y)$
is used after $T$ exactly when some paired iterate of $s$ starting at
$(s(s(x)),y)$ hits the first 2,488-step square footprint. The
required color is the square reference color at $(s(s(x)),y)$.
Both coordinates eventually stay in $[-2,1]$, which is disjoint from
that footprint. The program also checks the given seed's pose and
every required color at $T$. Sweeping backward across the old script
sets the required color at each newly included step to the old
pre-turn color there, checking consistency with its known post-color.

The implementation uses $[-256,255]^2$. The old trajectory before $T$
is checked to have radius at most 64. The program accepts budgets up to
320 steps. Moves alternate axes, so every tested predecessor is within
radius $64+160=224$. Outside the array all old and alternative initial
marks may be taken white. The old finite approach does not read them
and at $T$ the old board is white there. Any later white requirements
therefore already hold.

## Normalization and reverse enumeration

Remove equal final turns from the old and new prefixes while both
remain nonempty. Each removal preserves the aligned endpoint pose
one step earlier since the final turn and the pose after it determine
the previous pose. Three cases remain.

* With an empty new prefix, test the current immediate cost directly.
* With an empty old prefix, prepend any reverse walk ending in the
  original pose.
* With two nonempty prefixes, both final steps must read the site
  immediately behind the joined head. The new final turn is the
  opposite of the old one. It leaves the opposite color there, so the
  suffix can never read that site. Only a free site in the partial
  map qualifies. Reverse this forced first mismatch and retain the
  remaining new-step budget.

At each earlier reverse step the predecessor site is fixed. A known
post-color forces its complement as the pre-color. If the post-color
is free, try both pre-colors. Update the incoming direction by undoing
the resulting turn. At **every** resulting pose check whether the
current required black count has fallen below 126. This is why the
start needs no guess or bounding rectangle of its own.

## Work area

The arrays represent a finite work area. No edge wraps around. The
program checks that the given trajectory up to the checkpoint lies
within 64 of the origin in both coordinates. Successive steps
alternate axes. A reversed walk of length at most 320 therefore stays
within 224, inside the array indexed from $-256$ through $255$. Beyond
this area the checkpoint needs no black marks. Every black mark at
the checkpoint projects to one of the 741 reference marks, and each
coordinate moves by at most six under the initial projection.

## Pruning

For a segment with $R$ rights and $L$ lefts,
[`Suffix.Growth.turn_bound`](../../lean/Suffix/Growth.lean) proves
$R-3L\le6$. For the already fixed continuation, track the largest
$w=R-3L$ over its prefixes, including the empty prefix. Prepending a
right changes $w$ to $w+1$ and prepending a left changes it to
$\max(0,w-3)$. It suffices to track the new reversed steps, since
their prefixes are also prefixes of the full continuation.

Suppose the unknown earlier piece has length $m\le r$ and creates
$g$ black cells net. Its own score is $2g-m$. Concatenating a prefix
attaining $w$ gives $2g-m+w\le6$. Thus the maximum gain is at most

$$\min\{r,\lfloor(r+6-w)/2\rfloor\}.$$

If the current demand minus this bound is already 126 or more, no
continuation of this reverse branch can succeed. The table's cost
filter applies this estimate with $w=0$ before choosing a mismatch.

## Controls

The independent Python driver constructs three test inputs by
simulating the original seed. It checks the returned suffix words
through the checkpoint and 30,000 steps beyond. The C++ replay also
checks the full projected continuation.

* Start one step into the old trajectory with 127 cells. A single
  prepended turn recovers the original 126-cell seed exactly.
* At step 41 change the incoming direction to its opposite and the
  current cell to white. The next head is unchanged and the cell is
  never read again. With later unread cells removed this gives 136
  cells. The search replaces 15 old steps by 21 new ones and starts
  at $(17,3)$ north with 135 cells.
* Start immediately at phase 89 of the $(2,0)$ lap. It requires 763
  marks. A single turn cannot improve it. Two rights starting at
  $(-20,39)$ facing east suffice with 762 cells. For this control
  `--next-lap` uses the next checkpoint $(3,1)$ and the associated
  late-cut bound $2N+d\ge1590$.
