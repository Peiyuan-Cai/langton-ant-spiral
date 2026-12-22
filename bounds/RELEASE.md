# Earliest signed synchronization and the last disagreement

The [signed cost theorem](EDGE_LEAN.md) identifies each class by
$d=x-y$. Its representative begins at
$(x_0,y_0)=(\max(d,0)-8,\max(-d,0)-8)$. All offsets in this note
are zero-based, before the next turn. A release at offset $j>0$
refers to the previous turn, the one at index $j-1$.

## A finite test for the earliest join

Let $t$ be a verified checkpoint for a seed at signed entrance $(x,y)$.
Write $F(s)=700s+16s^2$ and put

$$m=F(x+y+16)-F(|d|).$$

The representative reaches this entrance at its own time $m$. If
the seed already matches *any* signed target at time $T$, that
target must have the same $d$. Its representative offset $j$
must satisfy

$$j=T+m-t,\qquad j\ge 0.$$

This follows from the absolute phase identity for common suffixes.
When $T\le t$, the only remaining test is equality of the turns
in $[T,t)$ with those in $[j,m)$. After $t$ the verified checkpoint
supplies all further turns. Compare backward from $(t,m)$ and stop at
the first mismatch or when either sequence runs out. The first step
of the common suffix is the earliest possible signed synchronization,
even if alternative starting sizes or offsets are allowed.

The Lean theorem `RectXY.Period.Edge.startup_test` proves this criterion
for an ordinary checkpoint $x,y\ge 0$. For a negative checkpoint, the
script also checks the intervening signed laps to a nonnegative pair.
These laps lengthen both prefixes by the same amount, so the answer
does not change. It verifies the infinite tail via the regular guard.

## Exactly which preceding turns may differ?

Suppose $T,j>0$. The site immediately behind the matching pose is
fixed by its position and incoming direction. Both ants came from
that site, after aligning their poses by a translation and rotation.
Different preceding turns imply opposite colors there just after
the two moves. If the site were ever revisited, the identical
future turns would force identical colors at that visit. Thus the
preceding site must have been visited for the last time.

Conversely, if the site is never read again, prescribe the opposite
preceding turn and turn the prior heading around. This reaches the
same pose. Select the required black sites of the suffix, adding the
predecessor site exactly when the new turn is left. The resulting
finite board agrees forever from its second turn. The preceding
mismatch and uniqueness of the clock offset preclude any earlier
signed synchronization.

For a suffix with $n$ required black sites, the exact population
immediately before such a mismatch is therefore **at least** $n$ if
the reference previous turn is L, or $n+1$ if it is R. Both bounds
are attained by the construction. The one-step characterization
and minimum hold for every ant. The inference about the *earliest*
match among all signed targets also uses suffix rigidity.

[Release](../lean/RectXYEdge/Release.lean) proves the general
characterization (`release_iff`) and cost (`Opposite.required`,
`release_cost` and `release_witness`). In the signed setting,
[RectXYEdge](../lean/RectXYEdge.lean) proves `necessary_release`
and `first_release`. Both exclude the boundary cases $T=0$ and $j=0$,
where there need not be a preceding pair of turns to compare.

## A four-mask description

The remaining formulas are a finite Python check plus a geometric
argument. They are separate from the Lean theorems above.

Mark a letter precisely if that read is the last visit to its site.
The marked subset of a lap is a concatenation of just four masks.

| Word | Marked L | Marked R | Total |
|---|---:|---:|---:|
| Each B | 25 | 23 | 48 |
| A | 37 | 31 | 68 |
| V except the final copy on a side | 8 | 0 | 8 |
| Final V on a side | 5 | 0 | 5 |

For a nonfinal V the marked indices are $7,13,16,17,18,26,27,28$.
The final V drops precisely $16,26,27$. The checker prints the
indices in B and A too. Therefore a full signed lap, with
$u=x+8,\ v=y+8$, has $100$ marked R and $148+16(u+v)$ marked L.
All of these supply possible last mismatches in the next phase.

The immediate cost at every phase follows without storing the
board. Start at $485+16(u+v)$. A left turn decreases the demand by
one. A right turn increases it by one unless the R is marked,
in which case it leaves the demand unchanged. Only that single
cell can change its demanded status. This gives a gain of eight
per corner and zero per connector, totaling 32 per lap.

### Why the masks persist

For the nine pairs $0\le u,v\le 2$,
[release_masks.py](release_masks.py) checks the exact ordered traces.
A site is marked if there is no later visit in this lap and no visit
in the infinite subsequent laps. The latter test terminates by the
[fold reduction](PERIOD.md).

Now increase one parameter from $h$ to $h+1$, with $h\ge 2$.
Use the site-dependent alignment in
[the comparison proof](../lean/RectXYPeriod/Compare.lean).
For each visited site, the fold matches all its ordered reads within
the lap, then all later laps. In every corner and every connector
run of fixed length, the occurrence at a given word index maps to
the occurrence at that same index. On a lengthened run, match the
first copies if the site is on the front half of the cut, and match
the last copies if it is on the rear half. In either case the one
unmatched connector is disjoint from the site. Thus the last-read
flag is transferred for each corresponding occurrence.

The only possible change in template is the penultimate V of the
enlarged run matching the final V of the smaller run under alignment
at the front. This could matter only at indices $16,26,27$. Each of
those positions always lies on the **rear** half. For the west,
south, east and north runs respectively, the rear margins for a
site $(a,b)$ are $9-b,\ a+8,\ b+8,\ 8-a$. Nonnegative means rear.
The transverse sign used by the fold is fixed on the entire run,
by [the wall bounds](../lean/RectXYPeriod/Boxes.lean). Hence the
other parameter has no effect on these margins.

At $h=2$ the reader can check the penultimate V in pair $(3,3)$.
The minima of the three margins in the four runs are $2,1,0,2$.
Increasing $h$ by one makes the run start two units farther back
and adds one connector advancing four units. The penultimate
connector thus moves two units farther into the rear half, adding
two to every margin. This proves the transfer for every larger
parameter in either axis.

## Equality in the startup inequalities

The same checker gives a refinement of the Lean bounds. This
classification uses the release masks and two further short
Python trees. It is a paper and program argument.

Fix an entrance $(u,v)$ in natural coordinates and put
$h=16(u+v)$. Write $N$ for the initial population. Equality
$2N+T=950+2h$ for a match to a suffix of this board is possible
only in the following cases. All three occur.

| Startup length $T$ | Startup turns | Suffix offset | $N$ |
|---:|---|---:|---:|
| 0 | empty | 89 | $475+h$ |
| 0 | empty | 108 | $475+h$ |
| 2 | RR | 89 | $474+h$ |

For synchronization at that entrance itself, equality
$2N+T=969+2h$ requires exactly one preliminary right turn
and $N=484+h$.

To see this, first consider the arbitrary-phase target. Later laps
raise its bound by 64 per lap. Offset zero has the higher
entrance bound. For $T=0$ use the two immediate minimizers. For
$T>0$ the turn before the match must differ from the prescribed
one. Otherwise the same inequality at $T-1$ is violated.

Let $b$ be the required population just before this disagreement.
The growth inequality gives $2N+T\ge 2b-5$. Thus a tie requires
$b\le477+h$. The preceding site must be released. Checking the four
masks against the phase costs leaves precisely offset 89, with
the last preliminary turn R. The check on all nine base pairs
suffices because inserting interior copies of V does not change the
cost at the end of the run. Every intermediate V has the same
profile, and an interior copy already appears on each side in the
base pairs.

For the remaining two tests, start with the exact demand at offset 89
or at the entrance. A backward R removes the previous site from
the demand, if present. A backward L requires that site to be
absent and inserts it. These rules include every legal history.
The search may also explore impossible histories, which is harmless
for excluding additional equality cases. At backward depth $k$ let
$n$ be the current required count. If $2n+k$ exceeds the
desired score by more than six, stop that branch by the growth
inequality. Record every node whose cost does not exceed the
desired score. At offset 89 force the first backward move to be R
whenever any move is taken.

Per base pair the offset-89 tree has 58 nodes and probes 16 sites.
Its only recorded paths are the empty one and RR. The entrance
tree has 70 nodes and probes 20 sites. Its only recorded path is R.
Each of these paths is attainable by the sharpness constructions.

For completeness, the checker verifies that at horizontal parameter
2 all its probed sites $(a,b)$ satisfy $a\le10,\ b\ge0$. In the
horizontally enlarged board their translates $(a-2,b)$ therefore
fold to $(a,b)$. At vertical parameter 2 one has $b\ge8$, so
$(a,b+2)$ folds to $(a,b)$ regardless of the sign of $a$. The
comparisons remain valid on further enlargements, first vertically
and then horizontally. The conditions also hold for all probes
whose status has already changed in the tree, by translation of
the preceding moves.

At the entrance the demand transfers directly by the fold identity.
At offset 89 the same applies to the remaining corner because the
fold translates each site of this corner back to the original side.
Thus the backward trees have identical membership decisions and
their populations differ only by the additive term $h$. This proves
the classification for all signed rectangles.

## Reproduction

From the repository root, the following example selects class $-2$
and lists the releases through the signed entrance $(-2,0)$.

```sh
work=$(mktemp -d)
python3 bounds/release_masks.py
python3 bounds/rect_release.py --pair -2 0 --table "$work/sites.csv" \
  --select 10281 --examples "$work"
python3 bounds/rect_release.py --seed "$work/j10281-opposite.json"
```

There are 2,160 choices among 11,472 positive offsets. At offset
10,281 the next pose is $(-7,-28)$ facing east. The preceding site
$(-8,-28)$ admits R instead of L. Both the direct goal and the
one-turn example require 692 black sites. The latter synchronizes
at $T=1$. Its JSON `steps` points to the later ordinary checkpoint.

Use `--seed PATH` with a rectangular JSON or a search `.in` file
to check an existing seed. Plain text input starts with the five
integers `steps start_x start_y heading count`, followed by the black
coordinates. For a plain text seed the signed checkpoint parameters
are recovered from the final pose. Both formats require the ant to
face north at the checkpoint in the stated paper coordinates.

The CSV gives the global representative offset `j` and its location
`x,y,offset` within a lap. The predecessor position is shared by
both versions. The field `before_heading` describes the alternate
predecessor. Heading numbers for north, east, south, west are
0, 1, 2, 3. The fields `required` and `before_required` give the
exact demands after and before this last disagreement.
