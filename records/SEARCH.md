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
