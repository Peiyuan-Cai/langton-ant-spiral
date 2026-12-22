# Reproducing the square seed search

The programs search for candidates. [Checking the history](README.md#reproduce-the-checks)
is faster and independent of the random number generator, compiler and
search order. The commands below use Bash, GCC 14.2.0 and libstdc++ on
x86-64 Linux. Run them in order from the repository root.

## From 173 to 170

The [original patch solver](../search/README.md) keeps the pose at the
comparison time fixed and allows the number of steps to vary. It branches
on unknown initial colours at their first reads. An unmodified excursion
can be reused when its prerequisites are met. A site whose last relevant
read is over can be used again. Several accepted changes may be needed to
obtain a net improvement.

```sh
set -eu
w=$(mktemp -d)
python3 search/boards.py --prepare "$w"
python3 records/check.py --export "$w"
g++ -std=c++20 -O3 search/search.cpp -o "$w/search"
"$w/search" "$w/741.in" "$w/173.in" 3 "$w/a" 100 8291 5 52000
"$w/search" "$w/741.in" "$w/a172.in" 3 "$w/b" 5200 2026121 6 49000
cmp "$w/a172.in" "$w/172.in"
cmp "$w/b171.in" "$w/171.in"
cmp "$w/b170.in" "$w/170.in"
```

The first two Python commands prepare a working directory and write the
expected inputs for comparison. The C++ programs use the input files named
on the command line only. See the [optimizer format](../search/README.md#rerun-the-final-search)
for the arguments and the meaning of the output files.

## From 170 to 167

[Projection](../search/project.cpp) flips the initial colour on a first
visit and can change a few more first reads nearby. When the new path
meets an old pose, the old suffix dictates the colour at every site it
will read, through the colour on its first visit there. At sites left
unread by this finite suffix, the future spiral can still impose a
requirement. The program computes these requirements in reverse. If a
prefix has already touched an incompatible site, the splice fails. On
untouched sites, set exactly the required marks to black. For those two
fixed path pieces this uses as few black cells as possible.

[Archive search](../search/archive.cpp) keeps alternatives grouped by cost.
It favours less frequently used changes and can revisit earlier edits in
a larger patch. The priority also depends on how much the edit changed
the route duration. Some runs improve after a temporary increase in cost.
These are search heuristics. The recorded edits are checked separately.

```sh
g++ -std=c++20 -O3 -march=native search/project.cpp -o "$w/project"
g++ -std=c++20 -O3 -march=native search/archive.cpp -o "$w/archive"
"$w/project" "$w/741.in" "$w/b170.in" 3 "$w/pa" 2 5 150 1100 3200 24 4
ANCHOR=1 "$w/project" "$w/741.in" "$w/b170.in" 3 "$w/pc" 4 6 128 1150 2600 16 4
"$w/archive" "$w/741.in" "$w/b170.in" 3 "$w/ar" 14700 874414 5 36000 "$w/pa.arc" "$w/pc.arc"
cmp "$w/ar169.in" "$w/169.in"
cmp "$w/ar168.in" "$w/168.in"
cmp "$w/ar167.in" "$w/167.in"
```

After the output prefix, `project` takes the decision count, maximum
Chebyshev radius, last decision offset, horizon, splice window, checkpoint
stride and permitted increase in population. `ANCHOR=1` makes the first
reversal an originally black first read. Each archive row describes the
changed cells relative to the input and the new comparison time. The
archive solver validates the imported candidates before using them.

## Shortening four sides

The first [edit from 167 toward 166](166/history.jsonl) changes the
geometry of the target. One fewer connector on each side removes four
lattice spacings per axis. The comparison point moves from the beginning
of lap 3 to the beginning of lap 2. To preserve trajectories near the
corners we translate the four parts of the board inward and solve new
paths in the intervening strips.

| Side | Local $(u,v)$ | New columns $[a,b]$ | Marks removed | Inserted | Time change |
|---|---|---|---:|---:|---:|
| North | $(x,y)$ | $[5,9]$ | 5 | 7 | −664 |
| East | $(-y,x)$ | $[9,13]$ | 8 | 8 | −92 |
| South | $(-x,-y)$ | $[1,4]$ | 2 | 3 | −560 |
| West | $(y,-x)$ | $[11,14]$ | 3 | 2 | −360 |

At each side, remove the old marks in $a-2\le u\le b+2$ with $v>0$.
For the surviving marks, translate $u$ by $+2$ on the low side of the
gap and by $-2$ on the high side. Use the north or south rule for the
horizontal component and the east or west rule for the vertical component.
Transport the starting pose in the same way. Insert the listed replacement
marks at local coordinates $(u,v-2)$, undoing the rotation for each side.
[contract.py](contract.py) implements these operations, including the
choice of side on each axis.

We searched for the replacements using the same excursion constraints
as for local patches. In each rotated frame the old strip contains four
more columns than the new strip. Moving each exterior segment two units
towards the gap gives an entry and exit problem on the narrower strip.
The search can let the ant revisit exterior sites after their final
required read. A partial solution for one side alone gives no guarantee
that the four choices fit together. The recorded full board passes a
new simulation and the projected guard check.

This step **increases** the cost to 169 and shortens the startup by
1,676 moves to 24,622. The new starting pose is $(23,5)$ facing north.
A new archive search in this geometry then reduces the count.

```sh
"$w/archive" "$w/741.in" "$w/contract-167-1.in" 2 "$w/ba" 12000 745334 5 36500
cmp "$w/ba166.in" "$w/166.in"
cmp "$w/ba165.in" "$w/165.in"
cmp "$w/ba164.in" "$w/164.in"
cmp "$w/ba163.in" "$w/163.in"
```

The first export command generates `contract-167-1.in` by applying the
four strips to the 167-cell board.

## From 163 to 159

At this stage we added [two small lists](../search/hints/) of proposals
from earlier searches on the 163-cell board. The files contain 70 rows.
After validation and deduplication the pool consists of the original
board and 48 alternatives. These proposals influence the sampling order.
The winning chain itself begins at the 163-cell board and contains 45
edits, with no imported ancestor.

```sh
"$w/archive" "$w/741.in" "$w/163.in" 2 "$w/rd" 13074 89344 6 34000 \
    search/hints/tu.arc search/hints/tx.arc
for n in 162 161 160 159; do
    cmp "$w/rd$n.in" "$w/$n.in"
done
```

Keep the order of the two files. Each row gives an ID, black count, delay,
two placeholders, the number of trigger pairs (zero in these files),
a count of changes and the sites toggled relative to the 163-cell board.
A site $(x,y)$ is encoded as $128(y+64)+x+64$. The first 159-cell
solution appeared at iteration 13,073, counting from zero. The
[recorded changes](README.md#how-the-search-progressed) are sufficient
to check each board without rerunning this search.

## Bending the four strips

The first [three changes from 159](158/history.jsonl) prepare the next
search. We combine two compatible local alternatives, bringing the count
to 161. The second change removes a connector from each side. Near the
middle of the board, a straight strip can intersect several pieces of
the trajectory that would all have to be replaced. Here we allow the
strip to bend between rows. A row `[v,a,b]` in `bends` changes the limits
to $[a,b]$ starting at $v$, in the rotated coordinates above. Each new
pair of limits persists until the next bend.

| Side | Initial columns | Bends | Time change |
|---|---|---:|---:|
| North | $[-3,0]$ | 13 | −708 |
| East | $[2,4]$ | 11 | −448 |
| South | $[-1,2]$ | 4 | −556 |
| West | $[4,7]$ | 0 | −292 |

The pose moves from $(23,5)$ to $(21,3)$. The count rises to 171, while
the time to the new comparison falls from 25,250 to 23,246. The strips
remove 17 marks. Two more are removed during the corrections and 29 are
inserted. The third
change reuses a three-mark saving from a search in another geometry.
This produces a start with 168 marks and a delay of 23,378. All three
intermediate boards pass the full comparison check.

![Three bending strips and the 156 to 155 edit](../figures/seams.svg)

```sh
python3 records/check.py --export "$w" --save-edits
"$w/archive" "$w/741.in" "$w/edit-159-3.in" 1 "$w/r" 12699 803513 6 37700
for n in 158 157 156 155; do
    cmp "$w/r$n.in" "$w/$n.in"
done
```

The 155-cell board appears at iteration 12,698. The last improvement
also has a short, deterministic reproduction. Keep the 156-cell board
fixed outside $[17,25]\times[-15,-12]$ and try every layout of zero, one
or two marks inside. There are $1+36+630=667$ layouts. Require the
comparison pose and guard for lap 1 within 23,502 moves. Exactly one
passes. It replaces $(19,-14),(23,-12),(25,-13)$ by $(17,-12),(20,-15)$
and reaches the comparison pose after 23,426 moves. Uniqueness is
restricted to this window, target and time limit.

```sh
python3 search/window.py
```

## From 155 to 152

The [proposal file](../search/hints/kpc155.arc) contains 420 alternatives
in sampling order. Its first contribution to the winning path changes
16 sites in the northeast. That alternative comes from a separate run
on 156 cells. We checked that its eleven intermediate changes can be
made after the southeast edit that reaches 155. At each stage the
southeast edit saves 76 moves. The [history to 154](154/history.jsonl)
spells out those eleven changes, then four more.

```sh
"$w/archive" "$w/741.in" "$w/155.in" 1 "$w/kz" 1124 583511 6 31500 \
    search/hints/kpc155.arc
for n in 154 152; do
    cmp "$w/kz$n.in" "$w/$n.in"
done
```

The search reaches 152 at iteration 1,123. The [last three edits](152/history.jsonl)
add two marks at $(15,25),(16,25)$, replace four marks by two, then
remove the temporary pair. They take the population through 156 and
154 to 152. No intermediate board of size 153 is required.
