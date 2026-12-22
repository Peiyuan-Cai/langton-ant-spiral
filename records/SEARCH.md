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
