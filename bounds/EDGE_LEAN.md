# Sharp synchronization costs for the full signed grammar

The Lean module [RectXYEdge](../lean/RectXYEdge.lean) covers every signed
offset $x,y\ge-8$ in the [fixed grammar](FRONTIER.md). Put $u=x+8$ and
$v=y+8$, so both parameters are natural numbers. With
$h=16(u+v)$, the exact answers are

| Target | Immediate population | Minimum of $2N+T$ | Population with a short startup |
|---|---:|---:|---:|
| Exact entrance | $485+h$ | $969+2h$ | $484+h$ with one turn |
| Arbitrary phase | $475+h$ | $950+2h$ | $474+h$ with two turns |

Here $N$ is the initial black population. After $T$ preliminary turns,
all future turns must agree with the target suffix. The initial pose can
be chosen freely. The arbitrary-phase target includes every later lap.
For immediate synchronization over all laps, the minimizing offsets
are exactly **89 and 108**, with offsets counted from zero. A cost above
the minimum at another phase does not constrain a different grammar.

A concrete corollary proves the existence of an aperiodic 474-cell
example that joins the smallest spiral at offset 89 after two right
turns. The [short startup enumeration](RECT_DELAY.md) reaches 468 cells
with 76 preliminary turns. Much smaller examples with longer startups
are consistent with these results. The inequality gives no positive
unconditional lower bound on $N$ when $T$ can be arbitrarily large.

## Geometry and the regular anchor

[RectXYPeriod](../lean/RectXYPeriod.lean) verifies the
[nine-state decomposition](PERIOD.md) on the full lattice. Every
prescribed ordered list of reads at a cell is identified with the list
for a projected cell in one of the nine base pairs
$0\le u,v\le2$. The same projection works at every later lap. The
argument is independent of whether a board exists for the prescribed
walk.

For each axis, passing to inverse images leaves the number of marks
in the four-line strip unchanged. Every point outside the strip has
one child, also outside. Every point in the strip has two children,
exactly one of them inside. This gives constant first differences for
the population. Knowing two successive counts at large offsets therefore
determines the count at smaller offsets, down to parameter 2.

[RectXYSigned](../lean/RectXYSigned.lean) uses this observation to
extrapolate in each axis separately from the already proved regular
family. It recovers the exact entrance and minimum-phase counts for
all $u,v\ge2$. Both folds are surjective, so consistency of the
prescribed reads at $(8,8)$ implies consistency at $(2,2)$. An actual
finite board is then constructed by the first-read rule. After eight
laps, the standard nonperiodicity result applies. This part uses no
additional large finite trajectory check.

## The eight exceptional pairs

The [terminal checker](../lean/RectXYEdge/Endpoint.lean) verifies the
549 required sites at $(2,2)$ by mapping them outward to the regular
anchor. Every proposed mark is required by the larger board, and the
geometric count rules out any omission.

Each exceptional pair uses a backward sweep through its four sides.
The [sweep](../lean/RectXYEdge/Sweep.lean) keeps two masks. The first is
a legal physical board at the end of the word, including its surplus.
The second records exactly the black cells with future reads. The
former checks consistency, the latter gives the immediate minimum.
The two counts maintained with the demand mask are its population and
the population in the strip that can lengthen.

A [guard](../lean/RectXYEdge/Guard.lean) certifies the 100 surplus sites
for each exceptional pair. The projected surplus is missed by the next
lap, and each missed site maps into the following guard. At $(2,2)$ a
672-site set closes under this transition. No assumption is made about
any cell outside the finite masks.

The eight cases verify in order of dependency. Pairs $(1,1),(1,2),(2,1)$
use the saturated anchor. Pairs $(0,2),(2,0)$ require one expansion of
an already verified boundary. The other three use a direct predecessor.
A final sweep at $(2,2)$ supplies the same detailed cost and color data
as in the exceptional cases.

## A common cost table and a common local view

For all nine pairs, subtract $16(u+v)$ from each demand count. The
ordered costs throughout each corner block agree exactly. The four
normalized minima are 475, 483, 491 and 499. A table of small integers
is stored with ten bits per entry. The sweep checks every entry,
including both endpoints of each block. The affine extrapolation
and single-axis strip counts transfer all of them to every signed pair.
Interior connector phases have at least three units of slack by the
connector suffix-gain estimate.

Translate the northwest corner back to its regular position.
At the end of its side the demands agree on the entire window
$[-23,-6]\times[36,47]$, with exactly 66 black sites. The connector
run lies to the west of this window. Consequently each earlier corner
phase has its local demand determined by the same backward sweep of
the corner word. The window includes all 56 predecessor probes for
cheap phases and all 14 probes for the entrance.

The [startup checker](../lean/RectXYEdge/Startup.lean) uses just this
local view together with the independently proved total cost. It
checks a finite predecessor tree, with the global population growth
bound handling all nodes of slack at least six. This yields sharp
startup inequalities for both targets.

The one-turn entrance construction removes a demanded mark. At offset
89 a two-turn construction removes one mark and leaves one surplus.
[The geometric exclusion](../lean/RectXYEdge/Ghost.lean) proves that
this extra site will never be read after the join. The construction
and both lower bounds concern the actual infinite ant dynamics.

## Suffix classes and their exact costs

Two ants that eventually follow this grammar share a common infinite
turn suffix if and only if their signed differences
$d=x-y=u-v$ agree. Their starting times, locations and headings may
differ. The necessary condition is the two-marker rigidity result of
[RectXYDistinct](../lean/RectXYDistinct.lean). For sufficiency, consider
a regular pair $(x,y)$ and another pair $(r,s)$ with $x-y=r-s$.
Advance the first by $r$ laps and the second by $x$. Both then use
the same pair $(x+r,y+r)=(r+x,s+x)$ and all later words coincide.

For two regular ant certificates, the small module
[RectXYDistinct.Equivalence](../lean/RectXYDistinct/Equivalence.lean)
proves `Joined.common_iff` and `Joined.match_iff`. It does not import
the signed cost certificates.

For signed entrance boards define
$$F(u,v)=700(u+v)+16(u+v)^2.$$
The increase in $F$ during one lap is exactly its length,
$1464+64(u+v)$. After eight laps,
$F(u+8,v+8)=15296+1212(u+v)+16(u+v)^2$. The last two terms
are the regular clock. Consequently the signed board $(u,v)$ at
offset $a$ and board $(r,s)$ at offset $b$ have identical future
turns precisely when

$$u-v=r-s,\qquad a+F(u,v)=b+F(r,s).$$

This includes offsets that precede the regular anchor. Necessity
follows by applying rigidity to the later regular joins. For
sufficiency, wait until the smaller pair grows to the larger one.
The clock identity makes the requested two offsets align.

[RectXYEdge.Classes](../lean/RectXYEdge/Classes.lean) defines
`Target d X T`. This means the ant with initial black set $X$
matches some signed board of difference $d$, at some offset, from
time $T$ onward. Equivalently it matches a suffix of the single
representative $(u,v)=(\max(d,0),\max(-d,0))$. Thus, in the whole
class $d$, the immediate minimum is $475+16|d|$ and the minimum
startup score is $950+32|d|$. Only the representative, at offset 89
or 108, realizes the immediate minimum. A two-turn startup attains
the score with $474+16|d|$ initial marks. See `same_iff`,
`suffix_index`, `class_cost` and `class_best` in `RectXYEdge`.

The requirement to match a signed turn suffix **at time $T$** is
important. Knowing only the eventual value of $d$ does not give
a positive lower bound on the population of the original seed.

See [Earliest signed synchronization](RELEASE.md) for the exact last
disagreement criterion, its witness and its sharp one-step price.
That note also gives a paper and Python classification of all equality
cases and the four release masks.

## Reproduction

From the repository root, regenerate the data in a temporary directory
and compare it with the checked-in files.

```sh
work=$(mktemp -d)
python3 bounds/rect_certificates.py --out "$work"
for file in "$work"/*.lean; do
  cmp "$file" "lean/RectXYEdge/$(basename "$file")" || exit 1
done
cd lean
lake build RectXYEdge RectXYDistinct.Equivalence
for lib in RectXYEdge RectXYDistinct.Equivalence
do
  lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 --run Inventory.lean "$lib"
done
```

The generator proposes data. Every finite certificate is checked by
the Lean kernel. No native evaluation axiom or trust in the Python
generator is required. The principal theorem names in namespace
`RectXY.Period.Edge` are `sharp`, `best_offsets`, `startup_sharp`,
`entrance_sharp`, `example475` and `example474`.
