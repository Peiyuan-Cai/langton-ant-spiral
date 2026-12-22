# Sliding a cut between two ant paths

Take the first $t$ turns of ant A and continue with the infinite
turn suffix of ant B from offset $j$. Before testing the splice,
align the two poses at the cut by a translation and a quarter-turn
rotation. This alignment is unique because position and incoming
direction are specified. The donors need not occupy the same place
on the lattice.

If $t,j>0$ and the preceding turns agree, replace $(t,j)$ by
$(t-1,j-1)$. The concatenated turn sequence is identical. Moreover,
undoing a known turn determines the previous position and heading.
The same rigid alignment therefore works at the new cut. Repeating
this operation preserves every feasible starting board and its
population. It stops at zero on either side or at a disagreement.

At a disagreement both paths reached the same pose from the same
previous site. The opposite turns left opposite colors there.
The common continuation must never read that site again, by the
[release criterion](RELEASE.md). Thus only offsets immediately after
a last visit need testing in addition to the two zero cases.

## Computing the least board for a fixed cut

Let $P$ be the sites read by the prefix. Their first reads force
$b$ initial black sites. Their last reads fix all colors on $P$ at
the cut. Let $H$ be all sites ever read by the suffix, with $D$
the subset whose first suffix read is black. If any color disagrees
on $P\cap H$, the splice is impossible. Otherwise its minimum
initial population is

$$b+|D\setminus P|.$$

All marks counted here are necessary. They also suffice. Place the
$b$ marks forced by the prefix, add exactly $D\setminus P$, and
leave the rest white. The added marks survive the prefix untouched.
Every first suffix read is then correct, and repeated reads are
fixed by toggling.

## Reproducible example

From the repository root run

```sh
work=$(mktemp -d)
python3 bounds/sliding_cut.py --save "$work/seed.json"
python3 bounds/rect_release.py --seed "$work/seed.json"
```

The example joins the blank ant's first five turns, `RRRRL`, to
the smallest signed square at offset 92. Sliding the common `RRL`
gives the cut `RR` at offset 89. The script independently reconstructs
both minima and compares the *entire* boards. Each consists of 474
black sites with the ant at $(0,23)$ facing east. It replays the
finite word and checks the infinite guard. A deliberately incompatible
splice using L before offset 90 is rejected.

This is an illustration of the exact splice test. The 474-cell
example is the same two-turn witness as in [the signed minimum
theorem](EDGE_LEAN.md). The method does not require either donor's
whole initial board to be preserved.
