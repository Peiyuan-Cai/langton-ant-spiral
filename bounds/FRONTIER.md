# How far can the four-corner grammar be shortened?

Fix [the same corner blocks and connector](../RECTANGULAR.md). In this
note the two parameters can be **signed**. A prescribed lap starts at
$(-8-2x,40+2y)$ facing north and has the word

$$W(x,y)=B V^{11+y}\ B V^{9+x}\ B V^{9+y}\ A V^{9+x}.$$

The next lap has parameters $(x+1,y+1)$. We consider the infinite list
of these complete laps and suffixes beginning inside them. Every
exponent must have a nonnegative integer value.

**A complete starting lap is feasible precisely when both parameters
are at least $-8$.** The smallest pair is $(-8,-8)$ with connector
counts $(3,1,1,1)$. This gives an entrance with 485 black cells. It
reaches the original reference entrance after 15,296 turns. At that
instant the board agrees with the reference everywhere that the
reference will ever read.

![Three square entrances at the same scale with their exact costs](../figures/entrances.svg)

The picture shows the black cells needed before the first turn of each
chosen lap. One can instead start partway through it. The count below
each board gives the exact cost of starting at offset 89, using a
different board. Run `python3 figures/entrances.py` to regenerate the figure.

Let $h=16(x+y)$. The costs in [the nonnegative case](RECT_OPTIMAL.md)
continue to hold for all the legal signed pairs.

| Specified synchronization | Minimum black count at that instant | Sharp lower bound on startup score |
|---|---:|---:|
| Start of this lap | $741+h$ | $2N+T\ge1481+2h$ |
| Anywhere in this lap | $731+h$ | $2N+T\ge1462+2h$ |

Here $N$ counts initially black sites and $T$ counts steps before
synchronization. Over the entire grammar, the minimum at a lap entrance
is 485. The minimum at an arbitrary phase is **475**, attained at offsets
89 and 108 of the smallest lap. If two startup turns are allowed the
minimum seed size is **474**. For unrestricted $T$ the inequality is
$2N+T\ge950$. It gives no positive universal bound on $N$ by itself.

These results concern complete legal starting laps and their suffixes.
They do not exclude a different path with fewer black cells, an earlier
partial lap that skips an obstruction, or a different spiral grammar.

## Why no connector slot can be empty

The last sixteen letters of either corner followed by the first
twenty-five of either corner give the same word

```text
RLLRLRRRRLLLLRLRRRRLRLLLLRRRRLRRRRLRLLRRR
```

In all four starting orientations it reads its start exactly twice, at
offsets 0 and 40. Both turns are R. The first read leaves that site black
and there is no intervening read to flip it, so the second must be L.
Every pair $BB,BA,AB,AA$ is therefore impossible. Setting $x=-9$ would
force $BB$ and setting $y=-9$ would force $BA$. Lower parameters would
give negative exponents.

## The 81 finite cases

For $-8\le x,y\le0$, let $r=\max(1,-x,-y)$. Follow $r$ prescribed laps,
which end at an entrance with nonnegative parameters. Compute the exact
demand at that entrance by taking the inverse image of the 741-cell
grid under $Q_{x+r,y+r}$. Move this demand backward to the beginning of
the walk. Each L inserts its site and each R erases its site. The checker
replays the entire proposed walk on that board and verifies the pose and
a closed discrepancy guard at the final entrance. The guard proves the
whole infinite continuation. Exactness of demand follows from the same
first-read rule as in the nonnegative case.

This calculation records the number of marks at every offset of the
first lap. Subtracting $h$ gives the same corner and lane boundary counts
as in the nonnegative case. The two minima are 731 after the subtraction.
At all 28 offsets below 734, the predecessor tests have the same 590
nodes and depth 16. At the lap boundary there are 49 nodes of depth at
most 13. The checker translates the probes back to northwest coordinates
and verifies their clearance. It checks the one- and two-turn equality
witnesses, including the fact that the extra site after RR is never read
during the rest of the finite prefix or afterward.

## Why the finite square covers the unbounded rays

Write $H_{a,b}(z)$ for the ordered list of reads at $z$ in the signed
lap $W(a,b)$ and $s$ for the one-coordinate shrink map. There are two
claims, valid wherever the displayed parameters define legal slots.

1. If $a\ge-8$, $b\ge0$, and $m\ge0$, then
   $H_{a,b+m}(u,v)=H_{a,b}(u,s^m(v))$.
2. If $a\ge0$, $b\ge-8$, and $m\ge0$, then
   $H_{a+m,b}(u,v)=H_{a,b}(s^m(u),v)$.

Both statements hold for each complete side, each complete lane and
each suffix of a corner. A lane means the copies of $V$ following one
corner. When both parameters are nonnegative these identities follow
from the two-axis comparison. Below is the argument for the mixed cases.

For the first identity, take $a<0$. The horizontal sides use shorter
lanes than in regular lap zero. Their turn words are prefixes of the
corresponding regular sides. Their vertical coordinates are translated
by $\pm2b$, so all visits on the top side have $v\ge3$, and all visits
on the bottom have $v\le-3$. Adding $m$ translates those sides vertically
out by $2m$. A base ordinate in either range has exactly that one inverse
under $s^m$. This proves the comparison for those two sides, including
their corner suffixes.

The west side of $W(a,b)$ is the regular west side of lap $b$ translated
by $2(b-a)$ horizontally. The corresponding side of $W(a,b+m)$ comes
from regular lap $b+m$ and its translation is $2(b+m-a)$. Translate
the query point back to regular coordinates and apply the regular
ordered-list comparison $m$ times. For any possible regular west
coordinate $c\le-3$,

$$s^m(u-2(b+m-a))=c\quad\Longleftrightarrow\quad u-2(b-a)=c.$$

The ordinate becomes $s^m(v)$, as required. The east side follows with
the opposite sign, using $c\ge3$. This argument applies to whole
lanes because the original lane comparison is separate from the corner
comparison. For any suffix of either corner, its ordinate is at least
three out on the corresponding side of zero, so translation gives the
same conclusion directly.

For the second identity, take $b<0$. Now the west and east lanes are
shortened prefixes of their regular lap-zero counterparts, with their
abscissas still at least three out. The south side comes from regular
lap $a$ and is translated vertically by $2(a-b)$. After the enlargement
its vertical translation becomes $2(a+m-b)$. For a possible regular south
coordinate $c\le-3$,

$$s^m(v-2(a+m-b))=c\quad\Longleftrightarrow\quad v-2(a-b)=c.$$

The north side uses the opposite sign. Corner suffixes translate
horizontally. This proves the second identity directly with the actual
corner blocks, without using reflection as a symmetry of the ant.

For an initial pair $(a,m)$ with $a<0$ and $m\ge0$, apply the first
identity at every subsequent pair $(a+i,i+m)$. Its ordered lists are
those for $(a+i,i)$ at the fixed projection $(u,s^m(v))$. Thus the
inverse image of the finite certified board for $(a,0)$ realizes the
entire infinite word. Indeed, at each individual site the sequence of
read colors alternates correctly from its prescribed initial color, so
the ant takes the prescribed turns by induction on time. Every marked
site is eventually read, giving exact demand. The other ray is identical
with the second identity.

Along a ray the relevant central strip contains exactly 16 marks at
each of the eight boundaries, as checked for the base cases. Corner
suffixes leave the strip untouched. Its enlargement adds exactly $16m$
marks at every corner phase. Lane interiors have demand at least the
terminal size minus one by the connector gain calculation. Every
predecessor probe in each low phase, in the boundary test and in the
equality examples has a unique translated inverse along the enlarged
axis. Thus the finite startup trees and equality examples carry over
without changing their slack. This finishes the argument for all signed
pairs.

## Reproduction and scope of verification

Run the following commands from the repository root.

```sh
python3 bounds/rect_frontier.py
python3 bounds/rect_examples.py --x -8 --y -8 --cover --examples "$(mktemp -d)"
cd lean
lake build RectXYFrontier
```

The JSON files use paper-frame `pos`, `heading` and `black`. Fields
`steps`, `x` and `y` refer to a later checkpoint with nonnegative
parameters. The optional `--cover` advances the checkpoint until every
initial black site has been read.

[RectXYFrontier.lean](../lean/RectXYFrontier.lean) formalizes the empty
slot obstruction. The signed feasibility direction and signed cost
bounds use the mathematical reduction above plus
[rect_frontier.py](rect_frontier.py). See also the [reduction to nine laps](PERIOD.md) and its
[formal statements](PERIOD.md#formal-scope).
