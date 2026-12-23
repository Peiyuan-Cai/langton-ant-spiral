# Shortening a transient by changing layers in time

The construction below found a square seed with 199 black marks. Its purpose
was to open a smaller geometric family for a subsequent search. Local edits
and two changes of the starting pose reduced this seed to 138 marks. A second
contraction from a 135-mark rectangular donor first gives 212
marks and then a 134-mark seed in the new family. Repeating the
compression from an intermediate 135-mark state reaches a square family
two layers before the original paper grid. This gives a 133-mark seed
after 69 more local changes. One more vertical compression, then
45 changes, gives a 127-mark rectangular seed. A donor substitution,
another compression and 49 changes give a **126-mark rectangular seed**.
All five constructions and one single-half example are reproducible here.

The [next contraction](../../rectangles/east/README.md#how-the-count-fell-from-126-to-116)
starts from the 126-mark board. From the repository root, run
`python3 rectangles/east/history.py` to combine its two saved halves
and check the 190 edits leading to 116 marks.

## Run

Use Python 3.10 or later. The reference argument points at the pinned
`gundersen741.txt` from this repository. The commands below assume the
current directory contains this README and the shell variable `GRID` holds
the absolute path of that file.

```sh
python3 -B demo.py "$GRID" work
c++ -O2 -std=c++20 search.cpp -o work/search
python3 -B demo.py "$GRID" work --search work/search
python3 -B short.py work
python3 -B square.py "$GRID" work --search work/search
python3 -B third.py "$GRID" work --search work/search
python3 -B fourth.py "$GRID" work --search work/search
```

The first command rebuilds comparison masks from the 741-mark grid
and replays the first five half-board witnesses. The four commands with
`--search` reproduce eleven half-board witnesses in total and compare
them byte for byte with the stored ones. For a Python-only replay, omit
the compiler and the second invocation of `demo.py`, then drop the
`--search work/search` argument from `square.py`, `third.py` and `fourth.py`.

The file `work/fourth126.json` uses rectangular indices `x=2`, `y=0` at
step 23,405. Its earlier signed comparison is at step 14,221 as recorded
in `work/fourth126.in`.

The file `work/third127.json` uses rectangular indices `x=1`, `y=0` at
step 22,269. The initial board in `work/third127.in` is identical and
the time in its header is the earlier signed comparison step 15,381.

The intermediate file `work/square133.json` is suitable for direct comparison using
the repository checker. It uses the original 741-mark pose at step
20,637. The corresponding `work/square133.in` uses the earlier signed
pose at step 16,045.

The inputs use the paper's coordinates, with north increasing the second
coordinate. Headings 0 through 3 denote north, east, south and west. White
means turn right and black means turn left. A seed file has header
`steps x y heading marks` and then one `x y` line per black mark.

## Construction

Choose a donor trajectory with a known endpoint. To shorten one coordinate,
use two copies of the walk shifted by +2 and −2 along that coordinate.
Call them layers 1 and 0 respectively. Split the board by a straight line
parallel to the shift. The split lets two searches proceed independently.
On the split itself prescribe the original sequence of crossings, shifting
each crossing by +2 if its along-line coordinate is below a threshold and
by −2 otherwise.

Within either half the ant can make different choices of layer on successive
visits to the same physical site. Search each maximal time interval of
departures in that half. Preserve the entrance and exit poses of the
interval after the prescribed shifts. An interval containing the very first
departure may start later in the donor tape and thereby choose its own
starting pose.

Suppose at donor times `t ≤ i` the sites in two chosen layers coincide.
The incoming axes agree because the shifts differ by four cells, and
incoming axes alternate with checkerboard parity. Retain the incoming
heading at `t` and the outgoing heading at `i`. There is exactly one turn
connecting them. If the incoming headings were opposite, the connecting
read is the complement of the original read at `i`. This replaces the
inclusive time interval `[t, i]` by one step. The direct search prefers
opposite incoming headings to avoid repeated representations.

For a longer connector, prescribe the last step's outgoing heading and
walk backwards for a bounded number of moves. Search for an earlier
incoming pose in either layer. Every accepted replacement changes the
duration by a multiple of four. Its endpoint displacement relative to the
original interval is even in both coordinates. Therefore the numbers of
horizontal moves and of vertical moves each change by even amounts. The
two counts change equally because the axes alternate from the same
initial axis and the total length changes by an even amount.

Work backwards through the intervals. At each cell the current color is
initially either required by the target or free. A proposed forward read
of bit `c` is feasible if the current color is free or equals `1 − c`.
After undoing this step, store `c`. Unconstrained cells still free at the
end are initialized white. This rule automatically enforces alternating
visits, even at sites shared by several different layers and intervals.

The two reconstructed halves have disjoint cells. Their shifted boundary
events have identical order and poses. Joining them therefore gives a
legal walk by induction over crossings. The replay program also runs the
combined seed from scratch and checks the terminal pose and every required
color.

## Examples

The signed pair `(a,b)` denotes a comparison pose `(-8-2a,40+2b)` heading
north. For the signed pairs used here, `target.py` obtains the necessary
finite mask by forcing the required turn words until both indices are
nonnegative and projecting the future read set. The mask file begins
with `x y heading count` followed by `x y bit` lines. These are finite
search checks. The infinite conclusion for a resulting seed still uses
the reference lap theorem and the applicable footprint argument.

* `inputs/signed138.in` starts at (17,1) north and reaches (−1,0) in
  19,186 steps. Its east half has 68 marks and its west half 70.
  Vertical shortening gives 119 east and 80 west. The new start is
  (21,−1) south. It reaches (−1,−1) at step 17,690 and the original
  reference comparison at step 20,050. The east plan uses 12 single-step
  joins and six connectors of lengths 6, 9, 3, 4, 10 and 7. The west
  plan uses eight single-step joins.
* `inputs/fold147.in` is a 147-mark donor at (−1,0). A horizontal
  shortening on its southern half, `y ≤ −5`, gives 89 southern marks
  and saves 372 steps for target (−2,0). The initial pose in the half-file
  is the first southern entrance. This example checks one half only.
* `inputs/cube135.in` starts at (18,2) north and reaches (−2,0) in
  18,080 steps. Vertical shortening with an east half `x > −2` and
  a west half `x ≤ −2` gives a combined seed at (19,−1) south. Each
  half has 47 excursions. The 12 east edits shorten the walk by 710
  steps, and the 13 west edits shorten it by 712 steps. The two costs
  are 124 and 88 marks. The new walk reaches (−2,−1) at step 16,658.

## Search interface

```text
search GOAL DONOR OUT AXIS SIDE CUT CENTER GAP WIDTH ALLOWANCE EXTRA BUDGET
    [LENGTH FREE_BLACK BEGIN1 END1 BEGIN2 END2 [CHECK_DEMAND
      [EARLY EARLY_LENGTH BONUS QUOTA [BEGIN END ...] [--allow-free]]]]
```

* AXIS is 0 for vertical shortening and 1 for horizontal shortening.
  SIDE is +1 or −1. AXIS 0 selects `SIDE*x > CUT` and AXIS 1 selects
  `SIDE*y > CUT`. Complementary cuts sum to −1.
* CENTER is the crossing threshold. GAP bounds `i − t` within one donor
  interval. WIDTH restricts the distance of a join from CENTER. The east
  search uses the descending line `start_x − 1 − x` clipped to the range
  from −2 to CENTER when CENTER is at least −2.
* ALLOWANCE bounds the extra marks relative to the corresponding donor
  half. EXTRA gives the number of edits allowed per excursion, plus one
  whenever the layer must change or the start is free. BUDGET bounds
  recursive search nodes.
* Providing the six optional arguments enables a projected cache and
  optional pruning by estimated earlier color demands. LENGTH sets the maximum
  connector length. FREE_BLACK bounds how many free sites in a connector
  may be assigned a black pre-color, with the first reverse choice also
  counted. The first step can be forced even when the budget is zero.
  The two half-open intervals specify donor times at which a reverse
  connector may begin. Zero lengths leave only direct jumps.
* CHECK_DEMAND defaults to 1. Setting it to 0 keeps the projected cache
  and disables pruning by estimated earlier color demands. This helped
  on the more compressed rectangular donor.
* The optional EARLY group changes the order of exploration. At free
  cells, try the donor turn first. For edits beginning in reverse at a
  donor time below EARLY, use EARLY_LENGTH as the maximum connector
  length. In this phase only launch a connector where known colors
  contradict the donor turn. Direct jumps remain available. An excursion
  of at least 202 departures ending before EARLY receives BONUS extra
  edits. QUOTA, when positive, limits work below each new recursive
  excursion of at least 252 departures intersecting a focus interval.
  The optional BEGIN END pairs append additional half-open intervals.
  The projected cache still uses the shorter nominal length throughout.
  A trailing `--allow-free` flag also permits early connectors at
  unrestricted colors, after a first attempt to retain the donor turn.
* The search is heuristic. The cache stores 64-bit signatures of colors on
  a predicted earlier footprint and the smallest current cost seen. It
  estimates which short excursions will remain intact. It can discard
  solutions. Every returned board passes an independent forward check.
  A failed search supplies no lower bound.

The solver writes `OUT.half` and `OUT.plan`. The half header is
`cut center start_x start_y heading delay marks`, followed by marks.
The plan header is `axis side cut center first_time first_layer`. Each
subsequent record is `t from_layer i to_layer replacement_length` in
chronological order. The actual turns can be recovered by replaying the
half. The examples do not need the search cache or any donor archive.

To try another contraction, retain the new donor in the same file format,
regenerate a target one index smaller and test complementary halves.
For example `python3 -B target.py "$GRID" -1 -1 square.goal` builds the
target for the first contraction here. Validate one side or a pair with

```sh
python3 -B replay.py square.goal inputs/signed138.in examples/east
python3 -B replay.py square.goal inputs/signed138.in examples/east examples/west work/joined.in
```

The optional intervals, center and cut depend on the donor. Iteration has
no guarantee of finding a compatible trajectory or lowering the population.

## Following the local reductions

After the temporal construction, replay the complete 67-edit chain with

```sh
python3 -B reduce.py work/temporal199.in work/-1_-1.goal work/temporal141.in work/temporal139.in work/temporal138.in
```

Each line in `reductions.txt` gives the new duration, new number of marks,
number of toggled cells and then the toggles as coordinate pairs. The
pose stays (21,−1) south. The edits were found by repeatedly resynthesizing
local walks, followed by transfer of edits from nearby signed and unsigned
donors. The first 64 edits reach 143 marks. A neutral change and a deletion
lead to 142. The final change toggles (7,−12), (10,−5) and (12,−5).

The resulting 141-mark seed reaches the signed target at 18,242 steps and
the original comparison at 20,602. All marks have been read by step 13,326.
The original comparison has 1,194 differing cells. The closure of this
difference set has 1,948 cells and is disjoint from the 1,277-cell first
lap footprint.

Two additional white reads reduce 141 to 139. Remove the two marks
(20,0) and (21,0), and start at (20,0) heading north. The first step turns
east and the second south. Both cells are now black and the ant has
exactly the previous pose at (21,−1). The new signed comparison time is
18,244 and the paper comparison time is 20,604. The reduction script checks
this state identity before writing the 139-mark input.

A second change of the initial pose saves one further mark. Starting with
the 139-mark seed, remove (17,−1) and (22,−5), add (18,−2), and start
at (17,−1) heading north. The script replays the new board and tests all
required final colors. This gives 138 marks at 18,254 steps, or 20,614
steps at the original paper comparison. All marks are read by step
12,487. At the original comparison the 1,189 differences generate a
closure of size 1,931 disjoint from the first lap footprint.


## Reducing the shorter rectangular seed

Run the following after the demo.

```sh
python3 -B short.py work
```

Each row of `short_reductions.txt` consists of
`steps start_x start_y heading cost count` followed by `count` pairs of
coordinates. Toggle those coordinates in the preceding initial board,
set the indicated pose and test the signed comparison from scratch.
The starting point of this list is the 212-mark construction in the demo.
Every row must pass the pose and required-color test. The final two
milestones must also reach the (0,1) comparison after two more laps,
4,720 additional steps in total.

The first 60 changes come from local trajectory searches at fixed pose.
They reach 137 marks after 17,090 steps. Row 61 removes (18,0) and (19,0)
and resets the start to (18,0) north. Two right turns then reproduce
the preceding state. This gives `temporal135.in`, which reaches (−2,−1)
at step 17,092. All initial marks have been read by step 11,489.

Row 62 applies a neutral 12-site change in the northwest, decreasing
the comparison time by 12. The last row deletes (−3,17) and (−3,19)
and adds (−4,17). The resulting `temporal134.in` reaches the signed
comparison at step 17,552 and the (0,1) comparison at step 22,272.
All initial marks have been read by step 11,833. The last two changes
were found using local searches with masks
transferred from earlier families. The transition list enables replay
without those archives.


## A second vertical compression

The donor `work/temporal135.in` is the intermediate board at row 61 of
the first rectangular reduction, before its final northwest changes.
This choice leaves a clear interval along the boundary between
`x = −2` and `x = −1`. The crossing threshold is `y = 8`. As before,
the whole chronology of shifted crossings is preserved.

The west search retains 75 marks and 7,471 steps. The east search uses
143 marks and 8,094 steps. The east half needed longer connectors.
A typical obstruction is that an otherwise unchanged donor turn would
write a different color from the one required by a subsequent visit.
Undo the prescribed turn only when its post-color agrees. At a conflict
the reverse motion must use the opposite turn. This is a useful place
to spend a longer search. In the successful early phase the connectors
may reach 41 steps. Outside the early phase the search uses at most eight.
The complete settings are in `square.py`.

The result is `work/square218.in`. The ant starts at (18,1) heading east.
It reaches (−4,36) heading north in 15,565 steps. Each line in
`square_reductions.txt` uses the same toggle format as
`short_reductions.txt`. The pose stays fixed throughout. Local searches
supply the first 61 changes, bringing the cost to 136. Transferring
earlier edits to the new frame and using them as starting points for
further local searches gives the final eight changes. Two neutral edits
of the 134-mark board are followed by the last saving. The final row
toggles (1,−11), (2,−9) and (5,−10).

The 133-mark board reads all initial marks by step 10,710. It agrees
with the signed comparison at step 16,045. Two more laps of lengths
2,232 and 2,360 bring it to the original reference pose (−8,40)
heading north. At step 20,637 there are 1,215 differences. The
projection closure has 1,841 sites and is disjoint from the 1,277-site
first lap footprint. This last comparison is at lap zero and requires
only the original square footprint theorem.


## A third vertical compression

The 133-mark intermediate board still has a usable split between
`x = −2` and `x = −1` at threshold 8. Keep that split and try one
further vertical reduction. The west half reaches 62 marks using
eight direct jumps. On the east side, allow an early connector of
at most 25 steps on either kind of cell. This gives 110 marks with
18 edits. Both halves have 45 excursions. Their delays are −404
and −832, respectively.

The merged seed `work/third172.in` starts at (18,−1) heading east.
At step 14,809 the ant reaches (−4,34) heading north. This is the
(−2,−3) signed comparison. Each row of `third_reductions.txt` uses the
same format as `short_reductions.txt` and is checked by a fresh replay.
The local trajectory changes leave the starting pose fixed. After 45
edits the board has 127 initial marks. The final edit removes (13,4)
and (13,7) from a 129-mark intermediate board.

Every initial mark is read by step 9,994. The signed comparison now
occurs at step 15,381. Three further laps of lengths 2,168, 2,296
and 2,424 reach (−10,40) facing north at step 22,269. At this (1,0)
rectangular comparison the board contains 2,026 black cells. Its
1,269 differences from the 757-mark comparison board map to 1,220
projected cells. Their closure contains 1,676 sites and avoids the
first lap footprint. The infinite conclusion for this last seed uses
the rectangular comparison argument.


## A fourth vertical compression with a donor change

The additional step here is to alter the donor **before** applying the
compression. Starting with the 127-mark board, delete (−9,19) and add
(−9,17), (−9,20) and (−6,20). The resulting donor has 129 marks.
It passes the same signed comparison at the same time, 15,381.
The boundary crossing times can change, but the full ordered list of
103 entrance and exit events at the line between `x = −2` and `x = −1`
is identical. The script checks each event by comparing the directed
pair of poses on its two sides. The changes are all west of the line.
Consequently the east trajectory within each individual excursion is
unchanged, by determinism.

This permits us to keep an east solution while looking for a more
economical west solution among many donors. The retained east half
has 85 marks, the new west half 88. Their respective delays are −404
and −400 steps. With the same threshold 8, the combined 173-mark board
reaches (−4,32) facing north at step 14,577. The starting pose is (18,−3)
facing east.

The 49 local edits in `fourth_reductions.txt` give the 126-mark seed.
Each record uses the same toggle format as the preceding lists. The
last change toggles (1,−3), (1,1), (3,−7) and (3,−5).
All marks have been read by step 9,390. The signed (−2,−4) comparison
is at step 14,221. Four further laps of lengths 2,104, 2,232, 2,360
and 2,488 lead to the (2,0) comparison at step 23,405. The ant is
then at (−12,40) facing north. The 2,069 black marks differ from
the 773-mark comparison board at 1,296 sites. Their projected
difference set contains 1,193 cells and its closure has 1,504 sites,
disjoint from the first lap footprint.
