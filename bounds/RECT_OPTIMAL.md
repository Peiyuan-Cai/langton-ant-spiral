# Sharp synchronization costs for the rectangular spirals

Use the coordinates of [Gundersen's paper](https://hexagonmath.org/pdf/2612.04270v1).
Fix any nonnegative absolute enlargement counts $x,y$ for the two
axes, as in [the rectangular construction](../RECTANGULAR.md). The four
sides of the lap form the word

$$B V^{11+y}\ B V^{9+x}\ B V^{9+y}\ A V^{9+x}.$$

It starts at $(-8-2x,40+2y)$ facing north. A phase $j$ is an offset
from this point, beginning with $j=0$ before the first turn. Set
$h=16(x+y)$. Suppose an ant started with $N$ black cells produces, after
$T$ turns, precisely the infinite turn suffix starting at this phase.
Write $M$ for its black count immediately before the first matching turn.

| Allowed phases within this lap | Least possible $M$ | Sharp startup inequality | Equality examples $(N,T)$ |
|---|---:|---:|---|
| Any | $731+h$ | $2N+T\ge1462+2h$ | $(731+h,0)$, $(730+h,2)$ |
| Lap start only | $741+h$ | $2N+T\ge1481+2h$ | $(740+h,1)$ |

The earliest matching time may be smaller than $T$. The bounds apply to
each specified join. They yield the exact minimum for immediate starts
and for delays of at most two turns in the first row. In the second row,
the immediate minimum is $741+h$ and the minimum with one turn of delay
is $740+h$. With $x-y$ fixed, the smallest bounds over the whole family
occur at $h=16|x-y|$. These inequalities alone give no positive lower bound on $N$ when $T$
is unbounded. The argument concerns trajectories matching this family
of suffixes.

Run `python3 bounds/rect_optimal.py` from the repository root. The script
checks only the base lap, two finite predecessor trees, and the equality
witnesses. The following argument carries those facts to every $x,y$.

## Exact demand

At an instant of the reference trajectory, mark exactly the sites that
are black and have a future read, including the read about to occur.
Call this set the demand. Equal turns preserve the relation between head
poses after aligning them by translation and rotation. Corresponding
sites are flipped simultaneously. Their colors at synchronization must
agree if they will be visited, since a disagreement persists to the first
such visit. Conversely, retaining only the demand and erasing all other
black cells reproduces the entire suffix by induction on the number of
turns. Thus demand size is the exact immediate minimum, regardless of the
pose as long as the board is normalized with it.

Let $s(a)$ add two on negative inputs and subtract two otherwise. Define
$Q(a,b)=(s^x(a),s^y(b))$, and $f(a,b)=(s(a),s(b))$. The rectangular
comparison identifies the ordered turn list at a site $z$ during lap
$(x+i,y+i)$ with the regular list at $Q(z)$ during lap $i$. Consequently the demand at
the start of this lap is $Q^{-1}(G)$, where $G$ is the printed 741-cell
grid. Indeed the canonical board starts with exactly this set, and every
mark is visited. In the base grid all 741 marks are visited by lap six,
as checked in [the square argument](SHARP.md). Equal-suffix coupling
transfers this statement to every occurrence of the lap. At the next
lap start the demand is $Q^{-1}(f^{-1}(G))$.

Going back one step, insert the read site for L or erase it for R. This
follows from the initial color at the read site and the absence of any
change to other sites. Across any word, each site's first read overrides
its terminal status. Sites with no reads keep that status.

## Corners and lanes

At every boundary between a corner and a lane, moving backward gives
the inverse image under $Q$ of the base demand at that boundary. For
the corner blocks this holds at **every** offset. To see the two parts
of this claim, split the ordered-list comparison into its components.

* The four corner blocks move by translations with components
  $\pm2x$ and $\pm2y$ in their respective quadrants. All their
  base reads have both absolute coordinates at least three. Every such
  site has just its translated site as preimage. This proves the ordered
  comparison for any suffix of a corner.
* For a lane from a corner $c$, `Corner.run_match` identifies the list at
  a site of the regular lane $m$ with the list at $f^m$ of the site on
  lane zero. Use $m=y$ on the west and east, moving their sites out by
  the signed amount $2(x-y)$ horizontally. Use $m=x$ on the south and
  north, moving them in by $2(x-y)$ vertically. For each base lane read site the preimage under
  this translated map equals its preimage under $Q$. For instance, the
  west lane reads only columns $c\le-3$. Both
  $s^y(a+2(x-y))=c$ and $s^x(a)=c$ mean $a=c-2x$.
  On the south lane with row $c\le-3$, both $s^x(b-2(x-y))=c$ and
  $s^y(b)=c$ mean $b=c-2y$. The east and north use the opposite signs. This proves
  the comparison for each complete lane, with no assumption about
  individual phases inside it.

The coordinate $a$ has $n+1$ preimages under $s^n$ when $-2\le a\le1$,
and exactly one otherwise. At all eight boundaries in the base lap the
central columns $[-2,1]$ and central rows $[-2,1]$ each contain 16 marks.
Their intersection is empty. Corner visits leave these strips untouched.
The cardinality increase for the inverse image at every corner offset
is exactly $16x+16y=h$.

The base sweep yields the following numbers before adding $h$.

| Corner | Start | Minimum in corner | Lane start | Lane end |
|---|---:|---:|---:|---:|
| NW | 741 | 731 | 749 | 749 |
| SW | 749 | 739 | 757 | 757 |
| SE | 757 | 747 | 765 | 765 |
| NE | 765 | 755 | 773 | 773 |

For each lane, $V$ has zero net gain $\#R-\#L$ and maximum suffix gain
one. The same holds for any positive number of copies. Moving backward,
an L adds one mark because it just made that position white. An R loses
at most one. Every phase inside the lane therefore needs at least the
terminal count minus one. The only minimizers are offsets 89 and 108
in the first corner.

## Startup time

The [universal growth estimate](SHARP.md) gives $2(M-N)\le T+6$.
Trace predecessor states backward from the demand $D$ and the current
pose. At depth $r$, compare $2|D|+r$ to the relevant right-hand side
in the table, using 1462 or 1481 before adding $2h$. If the difference
is at least six, the estimate handles the entire earlier history.
A nonnegative difference also certifies any path stopping right here.
To continue backward, the preceding read site is one unit behind the
current head. An R erases it. An L inserts it and is possible only if
it is absent from $D$. Undo the corresponding heading changes. This
may admit extra paths, since required white sites are ignored.

For the general bound, only 28 base phases have fewer than 734 marks.
They all lie in the northwest corner, between offsets 83 and 118. The
finite check uses 590 nodes with maximum depth 16 and 56 distinct queried
sites. For a lap-start join the analogous tree has 49 nodes, depth 13,
and 14 queried sites. Every one of these probes lies at $a\le-3,b\ge3$.
Thus in each enlarged instance the pose and every probe are translated
by $(-2x,2y)$. Every probed site has a unique inverse under $Q$.
Its membership and each insertion or erasure correspond exactly, so the
difference in cardinalities stays $h$. The same trees prove all cases.

## Equality witnesses

Start from the demand at offset 89. Undo two R turns. In base coordinates
the first predecessor site $(-16,38)$ is absent and the second $(-16,39)$
is marked. Erase the second mark and start there facing east. Two R turns
restore the demand with the single extra mark $(-16,38)$. This extra site
has no read in the remaining suffix of the base lap. The forward orbit of
its image under $f$ misses the base footprint until it repeats. Hence no
later lap reads it. The translated site has exactly the same property by
the corner, lane and whole-lap comparisons. The two-turn startup therefore
attains $2N+T=1462+2h$.

At the lap boundary erase the mark at $(-8,39)$, again using its translated
position, and start there facing west. One R restores the full demand and
the proper pose, attaining $2N+T=1481+2h$.

## Lean proofs and examples

The definition `RectXY.Optimal.Same X T Y j` means equality of the two
infinite turn sequences from times $T$ and $j$. It imposes no condition
on the poses. [Optimal](../lean/RectXYOptimal.lean) proves the exact
phase demand and both immediate minima for all $x,y\ge0$.
[Startup](../lean/RectXYStartup.lean) proves the two cost inequalities
and supplies boards attaining them. The initial grids used in the
examples need only the sites whose first relevant read is black.

From the repository root, the following commands build the proofs and
check the root files and declarations again. Both the manifest and
the Lean toolchain version are pinned in the [Lean project](../lean/README.md).

```sh
cd lean
lake build RectXYOptimal RectXYStartup
for lib in RectXYOptimal RectXYStartup
do
    lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 "$lib.lean"
    lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 --run Inventory.lean "$lib"
done
```

The [signed extension](FRONTIER.md) lets either axis shrink by up to eight
connector units. The [nine-state reduction](PERIOD.md) describes the proof
and its independent executable checks.
