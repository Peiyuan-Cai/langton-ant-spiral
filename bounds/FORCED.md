# The forced reverse path after a last disagreement

Consider a [signed rectangular spiral](PERIOD.md) at a
[release](RELEASE.md). Prescribe the opposite preceding turn.
How far can one go backward before encountering two possible moves?

Index letters from zero. Use four types of blocks, B, A, nonfinal V
and final V (denoted E). A release type is its block and the index of
the **letter before the cut**. Write the forward turn symbols in
**reverse chronological order**, starting with the disagreement.
Stop just before the first site with a free choice.

**For all 129 release types this word is determined by the block and
letter index alone, with one exception.** At E, index 28, it also
depends on the number $m$ of copies of V on that side. Its exact form is

```text
RRRLLLLRLLLLRLRL (RLLRLRRL)^m RLRLRLLLLRLLLLRRRRLRLLLLRLLLLRRRRLRLLLLRLRL
```

Here are examples. The price is the change in minimum required black
population from the cut to the beginning of the entire forced sequence.

| Block | Index | Forced length | Price |
|---|---:|---:|---:|
| B or A | 88 | 29 | +6 |
| B | 264 | 104 | −7 |
| A | 324 | 86 | −5 |
| Nonfinal V | 18 | 1 | 0 |
| Nonfinal V | 28 | 9 | +2 |
| E | 28 | $59+8m$ | +14 |

For a whole lap put $s=u+v=x+y+16$. Of the $248+16s$ releases,
$155+12s$ have a forced word of length one. The sum of the lengths
over all releases is $1507+56s$.

## Why the backward test is exact

The pose fixes the site just traversed. If the prescribed future reads
that site, its first read fixes the color now. A black site forces a
preceding R, a white site forces L. Undo that turn and include the site
in the prescribed future for all earlier probes. If the site is never
read, **both** turns are possible by choosing that site's earlier color.
This works with a finite board, since adding one step changes the
demand at only one site.

The first turn has been selected at a release. Its price is 1 for L
and 0 for R. Every subsequent forced L adds one required black site,
and every forced R removes one. Thus for any nonempty prefix of the
backward word its price is

$$\#L-\#R+[\text{first symbol is R}].$$

For example, at offset 89 the preceding letter is B, index 88.
The reverse word begins with RR and has length 29. Of its nonempty
prefixes only RR has $2\,\mathrm{price}+\mathrm{length}\le0$, attaining
zero. The full word has value 41. Any still earlier startup can
improve that score by at most six by [the growth bound](SHARP.md).
This gives another proof of the equality test at this offset, assuming
the last preceding turn disagrees with the reference.

## Finite calculation and extension to every size

The [checker](forced_words.py) tests all 36 laps with $0\le u,v\le5$.
It uses the [nine-state reduction](PERIOD.md) for the entire future
and maintains the first reads of the remaining portion of this lap
while sweeping backward. At each release it follows the reverse test
above through the first free probe. It checks the same word for every
occurrence of a type, using the displayed formula for E, index 28.

To prove the extension, increase **one** parameter. Denote the larger
value by $n$ and assume $n\ge5$. Use the corresponding horizontal or
vertical fold of [the comparison](PERIOD.md). At a site $q$ in the
enlarged walk, all complete later blocks and laps have the same
ordered reads as at the folded site in the smaller walk. We explain how
to include the partial block at the cut and the extra reverse probes.

Call the half containing the start of a lengthened run the front and
the other half the rear. The signed margin of a point with coordinate
$a$ on the increasing axis and fold threshold $c$ is $a-c$ for the
upper half and $c-1-a$ for the lower half. A nonnegative value suffices
for membership. The checker verifies the following minimum margins at
$n=5$, including the first free probe.

| Sites tested | Required half | Margin |
|---|---|---:|
| Corner probes | That corner | 7 |
| Connector probes, run length unchanged | That side | 12 |
| First V | Front | 7 |
| Penultimate V | Rear | 1 |
| Final V, constant words | Rear | 5 |
| E, index 28, remaining canonical letters | Rear | 9 |
| E, index 28, head | Rear | 7 |
| E, index 28, first reverse loop | Rear | 3 |
| E, index 28, last reverse loop | Front | 11 |
| E, index 28, tail | Front | 13 |

All these margins increase by two with each further enlargement in
that axis. Indeed the indicated ends move outward by two each time.
The other parameter can also exceed five. For corners and lengthened
runs its only effect on a margin is through the sign of the transverse
coordinate. At transverse parameter five the checker tests both the
current and limiting signs. For an unchanged run, varying the other
parameter can insert more connectors or reverse loops. All are shifted
copies **along** the run with unchanged normal coordinates. Here the
checker tests both possible cut thresholds on every probe shape.

### Constant words

Every reverse probe for a corner or a run of unchanged length translates
rigidly with the relevant corner or side. The margins ensure that it
folds back to the old probe. The remaining corner letters obey the
comparison for an arbitrary corner suffix. In an unchanged run the
remaining copies and letters translate rigidly with the probe.

For a lengthened run, consider each probe separately. A front probe
matches the old copy with the same index from the start. The unmatched
last copy contributes no visit. A rear probe matches by index from the
end. In both cases the remaining part of the current copy translates
with the probe. The first and penultimate margins ensure a nonfinal
copy always matches an existing nonfinal copy. A final copy matches
the old final copy. Consequently the old word at the matched cut is
the same, even if different probes use different alignments.

For each such comparison the whole proposed reverse path translates
rigidly relative to its cut pose. Hence any previous reverse visits
to this particular probe are also identical. Every forced color and
the final free choice transfer, by induction through the proposed word.

### E, index 28

For the lengthened run the unused three canonical letters lie on the
rear side. Each old site of these letters has a unique translated
preimage because the new margin is at least four. Thus the full
canonical suffix after the cut obeys the ordered-read comparison.

Treat the proposed reverse path as a sequence of labeled sites. Mark
its initial disagreement specially and append a free-probe symbol at
the end. Split it into the 16-symbol head, $m$ loops, and the 43-symbol
tail with its free probe. Each loop preserves the heading and moves
back by exactly one connector displacement, as the checker verifies in
all four orientations. The head therefore translates with the rear
corner and the tail with the front. Their old sites again have unique
translated preimages. For the loops, align from the beginning on the
rear half and from the end on the front half. The unmatched last or
first loop has no visit at the query site, by the loop margins.

This gives identical **ordered label lists at each site** after folding.
Those lists together with the canonical suffix's first read suffice for
the reverse test. The disagreement needs an unused site, all ordinary
symbols must undo the prescribed color there, and the free probe needs
a site with no prescribed color. Each condition holds on the smaller
path and transfers to the larger one. This finishes the induction.

## Reproduction

From the repository root, the following exports all 129 words.

```sh
work=$(mktemp -d)
python3 bounds/forced_words.py --table "$work/words.csv"
```

The calculation and comparison are a mathematical proof with executable
finite checks. They describe the first forced segment of a reverse
search. Beyond its final free probe the earlier turns are unrestricted
except by the continuing ant dynamics.
