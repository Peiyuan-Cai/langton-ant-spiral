# A nine-state decomposition of all signed rectangles

Use the same [corner blocks and connector](../RECTANGULAR.md) as in the
[signed frontier](FRONTIER.md). Put $u=x+8$ and $v=y+8$. The admissible
parameters are now all pairs of natural numbers. The ant starts at
$(8-2u,24+2v)$ facing north, follows

$$W_{u,v}=B V^{v+3}\ B V^{u+1}\ B V^{v+1}\ A V^{u+1}$$

and continues with $W_{u+1,v+1},W_{u+2,v+2},\ldots$.

The entire family is determined by the nine individual laps with
$0\le u,v\le2$. Their four corners are rigid and their variable
connector runs admit separate horizontal and vertical comparisons.
A closed first-read calculation on those nine laps gives an independent
way to certify feasibility and the costs below.

| Quantity for synchronization in the specified lap | At the entrance | At the least expensive phase |
|---|---:|---:|
| Minimum number of black sites at synchronization | $485+16(u+v)$ | $475+16(u+v)$ |
| Least startup score $2N+T$ | $969+32(u+v)$ | $950+32(u+v)$ |

Here $N$ is the initial black count and $T$ the number of preliminary
moves. The immediate minima occur at offsets 89 and 108. These results
concern exact turn suffixes of this grammar. They leave open the minimum
over arbitrary startup times and over all counterexamples.

## Two cuts

Let $q=(a,b)$. Define

$$
 c_x(b)=\begin{cases}-8& b<0,\\9& b\ge0,\end{cases}\qquad
 c_y(a)=\begin{cases}10& a<0,\\-8& a\ge0.\end{cases}
$$

The map $X$ adds 2 to $a$ when $a<c_x(b)$ and subtracts 2 otherwise,
leaving $b$ fixed. The map $Y$ does the same for the ordinate at the
second cut. A coordinate outside $[c-2,c+1]$ has a unique preimage,
two units farther out on the same side. Call those four central
coordinates the strip for this cut.

Write $H_{u,v}(q)$ for the **ordered list** of read colors at $q$ in a
prescribed walk, including all repetitions. The comparison is

$$
 H_{u+1,v}(q)=H_{u,v}(Xq)\quad (u\ge2),\qquad
 H_{u,v+1}(q)=H_{u,v}(Yq)\quad (v\ge2).
$$

Each identity holds for any nonnegative value of the other parameter.
It holds separately for each corner, each suffix of a corner and
each complete connector run. It therefore holds for the whole lap,
and for the corresponding pieces of every later lap, with the same
map on the query site.

### Geometry of the comparisons

Name the four sides by their initial corners, in order NW, SW, SE, NE.
Relative to the original lap zero, at $u=v=8$, the two coordinate
shifts are $16-2u$ on the west and $2u-16$ on the east, $2v-16$ on
the north and $16-2v$ on the south. Each corner and its first $V$
translate with that corner. Each final $V$ translates with the next
corner. This follows by adding the displacements of the words.
Each $V$ advances four units along its side with the same final
heading. On the north side the endpoint is the start of the next lap.

For clarity, the table gives the exact bounding boxes of the visited
sites on the original lap. Each entry lists the ranges of $a$ and $b$.

| Side | Corner block | First $V$ | Last $V$ |
|---|---|---|---|
| NW | $[-36,-6],[31,48]$ | $[-32,-28],[31,36]$ | $[-32,-28],[-9,-4]$ |
| SW | $[-40,-23],[-37,-7]$ | $[-28,-23],[-33,-29]$ | $[4,9],[-33,-29]$ |
| SE | $[7,37],[-41,-24]$ | $[29,33],[-29,-24]$ | $[29,33],[3,8]$ |
| NE | $[24,41],[6,46]$ | $[22,27],[38,42]$ | $[-10,-5],[38,42]$ |

For example, at $u\ge2$ the NW corner has $a\le6$ and $b\ge15$,
so it is strictly left of the strip $[7,10]$. The SW corner has
$a\le-11$, left of either strip. The SE corner has $a\ge-5$ and
$b\le-8$, to the right of $[-10,-7]$. The NE corner has $a\ge12$.
Thus each visited site has a unique inverse under $X$, exactly its new
translated position. This argument works for every suffix of the
corner. For $Y$ and $v\ge2$ the corresponding inequalities are
$b\ge19$ in the NW, $b\le5,a\le-7$ in the SW, $b\le-12$ in the SE
and $b\ge-6,a\ge8$ in the NE.

A run with unchanged length stays clear of the relevant strip, since
its successive copies of $V$ differ only by translation along that
side. On a lengthened run one new $V$ must be accounted for. Align
at the start if the query is on the side of the starting corner, and
at the end otherwise. All matched copies translate by the corresponding
two-unit shift. In the first case the unmatched last copy lies on the
opposite side of the cut. In the second case the unmatched first copy
does. Both statements follow from the last two columns of the table
after applying the corner offsets in the enlarged walk. The unmatched
copy therefore supplies no visit at the query site. This proves the
ordered-list identities, including visits to the same site from
different blocks.

## Nine transitions

Write $C(u,v)=(\min(u,2),\min(v,2))$. Define

$$
 P_{u,v}=Y^{\max(v-2,0)}\circ X^{\max(u-2,0)}.
$$

Apply the horizontal comparison first and the vertical one second.
They need not commute. All later lap histories at $q$ now coincide
with those of the pair $C(u,v)$ at the **fixed** site $P_{u,v}(q)$.

For $u,v\le2$, the next state of a query is

$$
 (u,v,q)\longmapsto (C(u+1,v+1),P_{u+1,v+1}(q)).
$$

In each state first inspect the current lap's list at the queried site.
An empty list allows passage to the next state. Repetition of an
unanswered state proves the site will never be read. The test always
terminates, since the absolute coordinates never exceed the maximum of
their initial absolute values and 12.

The checker proposes each entrance set $M_{u,v}$ by collecting sites
whose first read is L in a finite square. The following steps make the
initial choice of square harmless.

1. Replay the complete single lap from this finite board. Check every
   letter and the endpoint.
2. Verify that the resulting black set contains
   $P_{u+1,v+1}^{-1}(M_{C(u+1,v+1)})$. Test each surplus site for
   permanent absence in the next state. Exactly 100 surplus sites
   occur in each case.
3. Check that every member of the proposed entrance set has a witnessed
   future first read of L.

To see why these checks suffice, induct on the number of laps being
verified simultaneously for all nine states. For the inductive step,
the first lap is verified directly. The next state's trajectory is valid
for the shorter horizon by induction. Its inverse image under the
projection also follows the prescribed walk for that horizon. Indeed
the ordered list at every lifted site is identical to the base list and
starts with the same color, so all turns are correct by induction on
steps. The finitely many surplus sites are never used. This proves each
finite horizon and hence the infinite trajectories. Applying the
general projection gives the same conclusion for all $u,v$. The
inverse image of a finite set is finite, since each folding step has
at most two preimages per site. It follows in particular that a
missing black site outside the sampled square cannot invalidate the proof.

## Counting exact requirements

At a phase, the demand consists of exactly the black sites with a future
read. After aligning the ant poses, identical infinite turn suffixes
force identical colors at all future read sites by their first reads.
Conversely, retaining only the demanded black sites realizes that suffix.
Thus the demand size is the exact immediate minimum.

In the nine states the entrance demand is exactly $M$ by the three checks
above. Compute the demand backward from the next entrance, inserting
the current site for an L and erasing it for an R. Subtract $16(u+v)$
from each count. The nine boundary values, alternating between corner
and run boundaries, are

$$485,\ 493,\ 493,\ 501,\ 501,\ 509,\ 509,\ 517,\ 517.$$

At every boundary the demand of an enlarged walk is the full inverse
image of the corresponding base demand, by the ordered-list identities
for all remaining blocks. On a single axis a site in a strip gains
exactly one preimage at each additional fold, and all other sites
always have one. The checker verifies exactly 16 marks in the appropriate
strip whenever that coordinate of the base pair is 2.

For the two-axis case at $(2,2)$ take vertical preimages first. The
checker verifies that each boundary demand avoids both rectangles

$$[-10,-7]\times[0,11],\qquad [7,10]\times[-10,-1].$$

Whenever the abscissa could belong to a horizontal strip, the ordinate
therefore has one vertical preimage at every depth and retains its sign.
The number of marks in the horizontal strip stays exactly 16 under the
vertical expansion. Thus the total cardinality increase at every
boundary is $16(\max(u-2,0)+\max(v-2,0))$.

Inside a corner, each visited site has a unique translated inverse.
Every backward insertion or erasure changes the count by the same
amount in both walks. The complete corner profiles transfer with the
same offset. For an interior point of a connector run the demand is at
least the terminal count minus one, because the maximum gain of any
suffix of $V$ is one and the complete connector has net gain zero.
The nine finite profiles attain the normalized minimum 475 precisely
at offsets 89 and 108. The transferred profiles prove the stated sharp
immediate bound for every pair.

## Startup score and reproduction

The [predecessor trees](RECT_OPTIMAL.md) apply without changing their
slack. The nine-state checker verifies all low phases, the entrance
and the one- and two-turn equality examples. In every axis that can
lengthen, each predecessor probe in a tree has a unique translated
inverse. Thus all insertions and erasures along the trees transfer
with the same cardinality offset. Phases with normalized demand at
least 478 satisfy the score bound by the growth estimate alone.

Run the following command from the repository root.

```sh
python3 bounds/rect_period.py
```

This is a mathematical proof with finite executable checks. It is
independent of the 81 longer paths used in [the first signed
calculation](FRONTIER.md).

## Formal scope

* [RectXYFrontier](../lean/RectXYFrontier.lean) excludes a pair of
  adjacent corners separated by zero copies of the connector.
* [RectXYPeriod](../lean/RectXYPeriod.lean) proves the projection
  of the entire history and its surjectivity. This part concerns
  prescribed paths and needs no realizability hypothesis.
* [RectXYSigned](../lean/RectXYSigned.lean) proves the entrance and
  immediate optima and the phase-89 example in Lean for $u,v\ge2$,
  equivalently $x,y\ge-6$. Its `example539` is a concrete existence
  theorem for a 539-mark aperiodic turn sequence.
* [RectXYEdge](EDGE_LEAN.md) handles the remaining eight base
  pairs, extends the entrance and phase bounds to every $u,v\ge0$,
  and proves the sharp costs for arbitrary startups. The earlier
  [Python computation](rect_period.py) remains an independent check.

To check the formal statements, run the following from the repository root.

```sh
cd lean
lake build RectXYFrontier RectXYPeriod RectXYSigned
for lib in RectXYFrontier RectXYPeriod RectXYSigned
do
    lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 "$lib.lean"
    lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 --run Inventory.lean "$lib"
done
lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 --run KernelAudit.lean RectXYPeriod
```

A separate kernel replay checked 1,484 logical declarations across
37 local modules for `RectXYPeriod`. The inventory for `RectXYSigned`
contains 2,387 logical declarations across 69 modules, including
1,818 theorems. It found no local logical axiom, skipped theorem or
logical dependency on a skipped declaration. A separate kernel replay
also checked all 2,387 safe declarations for `RectXYSigned`. See the [trust boundary](../VERIFICATION.md#checks-after-compilation).
