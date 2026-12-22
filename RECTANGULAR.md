# Rectangular spirals with two independent axes

Choose any nonnegative integers $x,y$. The northwest entrance, before the
first turn, is $(-8-2x,40+2y)$ facing north in
[Gundersen's paper frame](https://hexagonmath.org/pdf/2612.04270v1).
Use the same corner blocks $B,A$ and connector $V$ as in the paper.
One lap reads

$$B V^{11+y}\ B V^{9+x}\ B V^{9+y}\ A V^{9+x}.$$

The lap lasts $2488+64(x+y)$ turns. It ends at the northwest entrance for
$(x+1,y+1)$. Thus the head moves two units west and two north per lap and
the signed difference $x-y$ stays constant. The diagonal $x=y$ gives the
original lap words. The choices $(1,0)$ and $(1,2)$ place the extra
connectors on different pairs of sides.

## Canonical boards

Define $s(a)=a+2$ for $a<0$ and $s(a)=a-2$ otherwise. Write $s^n$ for
iteration, with $s^0$ the identity. For a site $z=(a,b)$ use

$$Q_{x,y}(z)=(s^x(a),s^y(b)),\qquad f=Q_{1,1}.$$

If $G$ is the original printed grid of 741 marks, set
$M_{x,y}=Q_{x,y}^{-1}(G)$. Start with those cells black. The grid and
the pose may be translated and rotated together to place the ant at
the origin facing north.

A coordinate $a$ outside $[-2,1]$ has just one inverse under $s^n$,
obtained by moving $2n$ units farther from zero. Inside the strip the
inverse coordinates are $a-2n+4i$ for $0\le i\le n$. The grid has 16
black cells in the central columns and 16 in the central rows. These
sets are disjoint. Consequently

$$|M_{x,y}|=741+16(x+y).$$

This construction is independent of any finite buffer. A smaller
seed can reach the same turn sequence after an initial transient.

## Ordered visits and colors

Let $H_{x,y}(z)$ be the list of all turns prescribed at $z$ in the lap,
in order. Let $T_i$ denote the corresponding list on regular lap $i$.
The proof establishes the pointwise identities

$$H_{x,y}(z)=T_0(Q_{x,y}(z)),\qquad
H_{x+i,y+i}(z)=T_i(Q_{x,y}(z)).$$

Here is the geometry behind the first identity. Use the two vertical
sides from regular lap $y$ and the horizontal sides from regular lap $x$.
Each side includes its starting corner. Translate the west side by
$(2(y-x),0)$ and the east side by the opposite amount. Translate the
south side by $(0,2(x-y))$ and the north side by the opposite amount.
Their endpoints fit together with the required headings.

On each side, first undo the translation of the query site, then use
the regular side comparison repeatedly to reach lap zero. Every
possible base visit on that side has precisely the same preimage under
this operation as under $Q_{x,y}$. For instance, the west side only
visits columns $c\le-3$. Both $s^y(a+2(x-y))=c$ and $s^x(a)=c$ hold
exactly when $a=c-2x$. The other coordinate is unchanged by the west
translation. The other three sides use the corresponding half-plane
bounds. Concatenating the four ordered lists proves the first identity.
The second follows from $Q_{x+i,y+i}=f^i\circ Q_{x,y}$ and the regular
lap comparison.

The lists specify the legal reads at each site, including all repeated
visits. After a lap, every site needed in the future inherits its next
color from the projected base grid. The additional cells in the regular
enlargement rule are invisible to all later laps by Gundersen's Lemma 3.
Executing the lists in chronological order now establishes the trajectory
and restores the same color condition for the next lap.

## Nonperiodicity and distinct turn suffixes

Given a proposed period $P>0$, choose a sufficiently late lap with
$11+y\ge P$. Offset 15 in the first of its last $P$ western connectors
is an L. The same offset in the southwest corner is an R, exactly $32P$
turns later. Of the 32 successive gaps of length $P$ between the letters,
at least one has differing endpoints. This works arbitrarily late, so
no eventual period exists.

There is also a way to recover the signed difference from an arbitrary
infinite turn suffix. The 17-letter marker `RRRLRLLLLRRRRLRRR` occurs
only at the starts of $A,B$. A finite check scans every starting position
in the first block of each possible pair $(A,V),(B,V),(V,V),(V,B),(V,A)$.
It includes all windows crossing the boundary. At offset 235 the first
two corner blocks differ, with L in $A$ and R in $B$. Thus $A$ uniquely
anchors the northeast corner.

The next two runs give $A V^{9+x} B V^{11+(y+1)} B$. If two proposed
counts for one run differed, cancel the common copies of $V$. The next
blocks would be $V$ and $B$, whose letters at offset 15 differ. A shared
anchor therefore forces both absolute axis counts to coincide there.

Define $C(x,y)=1212(x+y)+16(x+y)^2$. It increases by one lap duration
under $(x,y)\mapsto(x+1,y+1)$. If two ants join at times $t,u$ with
parameters $(x,y),(v,w)$ and their turn suffixes agree from times $a,b$,
choose a common anchor late enough to be after both joins. Subtract its
within-lap offset from the two clocks to obtain

$$x-y=v-w,\qquad a+u+C(x,y)=b+t+C(v,w).$$

In particular, no two rectangles with different signed differences
share any turn suffix. The offsets $a,b$ can precede the joins.

## Finite joins and Lean verification

At a candidate join, compare the current board with $M_{x,y}$ in the
same frame. Project every discrepancy by $Q_{x,y}$, then close the
result under $f$. Disjointness from the regular lap-zero footprint
makes every discrepancy invisible forever. The finite mask checker
verifies all inverse images without clipping. The subsequent proof of
the trajectory uses the full infinite lattice.

From the `lean` directory run `lake build RectXY RectXYFamily RectXYDistinct`.

| File | Main declarations |
|---|---|
| [Basic](lean/RectXY/Basic.lean) | `RectXY.Checks` and `RectXY.safe_of_checks` |
| [Geometry](lean/RectXY/Geometry.lean) | `RectXY.finish` and `RectXY.history_project` |
| [Coupling](lean/RectXY/Coupling.lean) | `RectXY.Joined.next` and `RectXY.forever` |
| [Core](lean/RectXY.lean) | `RectXY.history_later`, `RectXY.nonperiodic` and `RectXY.not_highway` |
| [Family](lean/RectXYFamily.lean) | `RectXY.Family.family` and `RectXY.Family.cardinality` |
| [Distinctness](lean/RectXYDistinct.lean) | `RectXY.rigidity`, `RectXY.distinct` and `RectXY.distinct_from_reference` |
