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


## From 152 to 146 through a rectangle

Follow the first 78 steps of the [wide-board history](../rectangles/wide/history.jsonl)
to reach 146 marks on the wider spiral. Apply the two changes in the
[146-cell square history](146/history.jsonl). The first spends three more
marks in the southwest. The second cuts a strip out of each of the
northern and southern portions of the configuration. The ant starts
two columns farther west. The two changes in duration are $-508$ and
$-360$, so the 149-mark, 21,274-step board becomes a 146-mark,
20,406-step board. The comparison now takes place at the beginning of
the **first** square lap. Each contracted strip can bend at the rows
specified in the file. [The replay](check.py) uses the rectangular guard
up to the second contraction and the square guard thereafter.

```sh
python3 records/check.py --windows --export "$w" --save-edits
python3 rectangles/trace.py --export "$w" --save-edits
cmp "$w/edit-152-78.in" "$w/wide-78.in"
cmp "$w/edit-152-80.in" "$w/146.in"
```

## Two routes to 144

Deleting the mark $(-21,-5)$ yields the 145-cell square. Continuing the
same search supplies the 20,914-step donor. The other 144-cell donor
takes 21,102 steps and uses the [six edits](144/history.jsonl) from 145
marks. The first edit projects a set of changes from the wider spiral,
then removes the newly unread mark $(2,15)$. The remaining five edits
are local. The checker in [replay144.py](../rectangles/replay144.py)
includes the projected change and the unread mark before it is dropped.

```sh
"$w/archive" "$w/741.in" "$w/146.in" 0 "$w/v" 8299 507189 6 39200
cmp "$w/v145.in" "$w/145.in"
python3 rectangles/replay144.py "$w/741.in" "$w/145.in" "$w/second.in"
cmp "$w/second.in" "$w/144.in"
```

## From 144 to 143 by exchanging histories

The two 144-cell boards have identical ordered lists of 129 directed
crossings between rows 10 and 11. Keep the lower 98 marks of the
20,914-step board and the upper 45 of the 21,102-step board. This
[splice](../search/mosaic/README.md) preserves the full history on each
side and takes $13,036+8,394=21,430$ steps. The [28 recorded
edits](143/history.jsonl) also give a path to this same result by
transferring the changes in the 20,914-step donor to the lower half of
the other one. An [exhaustive check](../search/mosaic/HISTORIES.md) of
all compatible cell histories shows that these donors cannot reach 142
by this operation.

![Two compatible walks exchange their lower and upper halves](../figures/crossing.svg)

```sh
python3 search/mosaic/fusion.py "$w" "$w"
cmp "$w/alternate144.in" "$w/v144.in"
python3 search/mosaic/histories.py "$w" "$w"
cmp "$w/joined143.in" "$w/143.in"
cmp "$w/history-143-21430.in" "$w/143.in"
```

## From 143 to 142 by changing the trajectory

The [profile search](../search/profiles/README.md) retains inexpensive
variants with different visit histories around the original marks. It
moves $(-5,-11)$ two units north, spends one additional mark, relocates
three more marks and finally replaces four marks with two. This takes the
cost through 143, 144, 144 and 142. The following replay checks all four
intermediate results without the random search.

```sh
python3 search/profiles/replay142.py "$w/741.in" "$w/143.in" "$w/rebuilt.in"
cmp "$w/rebuilt.in" "$w/142.in"
```

One can also [move the comparison forward](../search/late/README.md)
by $r$ complete laps. That removes exactly $16r^2+488r$ color constraints
at the later boundary and allows additional trajectories.

## From 143 to 133 by shortening the vertical sides

The previous four changes lead to a separate branch. Starting again at
143, use the first 69 edits of the [narrow search](../rectangles/narrow/README.md),
followed by 64 edits, three compatible patches and three further
changes from the [slim search](../rectangles/slim/README.md). This gives
`cube135.in`. The [chronological contraction](../search/chronology/README.md)
moves an ant's visits between two shifted copies of its old trajectory.
It must preserve the order of crossings of a dividing line on both sides.

The first vertical contraction yields 212 marks. After 61 reductions,
the second starts at a different 135-cell donor. It gives 218 marks,
and another 69 reductions give [133](133/seed.json). This path uses
$69+64+6+1+61+1+69=271$ edits. Together with the first 320 changes
from 173 it gives the [591-edit history](../figures/research-edits.svg).
The following commands also check the four changes on the route to 142.

```sh
set -eu
a=$(mktemp -d)
b=$(mktemp -d)
w=$(mktemp -d)
g="$PWD/sources/gundersen741.txt"
python3 rectangles/narrow.py --windows --export "$a"
python3 rectangles/slim.py --windows --export "$b"
(
  cd search/chronology
  python3 demo.py "$g" "$w"
  python3 short.py "$w"
  python3 square.py "$g" "$w"
)
python3 records/chronology.py "$a" "$b" "$w" > "$w/path.jsonl"
cmp "$w/path.jsonl" records/133/history.jsonl
python3 verify.py "$w/square133.json"
python3 records/check.py --windows
```

The generated history records the comparison with the first suitable
nonnegative pair after each edit. A `target` field switches the comparison
to another rectangle and subsequent entries inherit that choice. For the
final square, the contraction program checks an entrance at $(-2,-2)$
after 16,045 turns. The two following laps take 4,592 turns, giving the
20,637-step comparison with Gundersen's reference grid.
