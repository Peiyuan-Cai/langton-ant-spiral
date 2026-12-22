# Replacing the southern patch of a 137-mark start

This directory reproduces a local 137-to-135 reduction for the signed
(−2, 0) spiral. The original discovery used profile-guided patch search.
The standalone solver here rediscovers the same board by searching one
fixed rectangle. It needs the parent and the finite target table. The
reference result is regenerated only for comparison.

## Run the positive control

Run from the repository root with a C++17 compiler and Python 3.10 or later.

```sh
set -eu
d=$(mktemp -d)
python3 rectangles/slim.py --windows --export "$d"
g++ -std=c++17 -O3 -Wall -Wextra search/south/southBox.cpp -o "$d/solver"
"$d/solver" "$d/m2_0.goal" "$d/choice-7.in" "$d/rebuilt.in"
cmp "$d/final-3.in" "$d/rebuilt.in"
python3 -B search/south/check.py "$d/m2_0.goal" "$d/choice-7.in" "$d/rebuilt.in"
```

The Python checker independently simulates both starts on an integer grid.
It compares the complete ordered exterior transcripts and checks the final
colors on all 13,011 protected sites. It uses only the standard library.

| Quantity | Parent | Result |
| --- | ---: | ---: |
| Initial black cells | 137 | 135 |
| Initial black cells in the rectangle | 9 | 7 |
| Interior steps | 192 | 264 |
| Exterior steps | 17,816 | 17,816 |
| Total steps | 18,008 | 18,080 |
| Final black cells | 1,853 | 1,851 |

Both ants start at (18, 2), facing north, and reach (−4, 40), facing north.
The edit removes (−7, −19), (−2, −19), (−2, −18), (−1, −17), (0, −16).
It adds (−6, −21), (−1, −19), (0, −18). The result also admits a
two-stage description. Moving (−7, −19) to (−6, −21) first gives another
137-mark start at time 18,004. The remaining four-for-two change then
gives the final board.

## How the search works

The rectangle is the set of integer cells with −8 ≤ x ≤ 1 and
−21 ≤ y ≤ −16. Record the ant's position and heading each time it enters
the rectangle and at the first exterior step after each visit. There are
35 such passages. None of the exterior initial marks may change.

The solver assigns an interior cell's initial color only when the ant
first reads that cell. A subsequent visit reads the color determined by
the intervening toggles. When an interior path exits, the position and
heading must equal those of the parent's next exterior step. The elapsed
time of the interior path may differ. Once the exit matches, the solver
skips the known exterior motion to the next entry.

This skip is valid by induction over passages. The first exterior segment
uses the common start and unchanged exterior colors. Each successful
passage returns the same exterior pose without changing any exterior
color. The next exterior segment therefore reads exactly the same
positions, headings and colors in the same order. A full replay verifies
the resulting board before the solver writes it.

The target table specifies a finite agreement condition. Its implication
for infinite spiral growth relies on the accompanying geometric proof.
This local search establishes no lower bound on the number of marks.

## Other inputs and limits

```sh
"$d/solver" "$d/m2_0.goal" "$d/choice-7.in" "$d/output.in" -8 -21 1 -16 12000000 3500
```

After the three file names, the optional four coordinates are left,
bottom, right and top, inclusive. They may be followed by a node budget
and an extra interior step budget. The command shows the defaults.
Both endpoint poses must be outside the rectangle. The implementation
uses a 128 by 128 arena with coordinates −64 through 63. It rejects
replays that read an outer edge site and limits editable rectangles to
1,024 cells.

A board starts with `steps x y heading count` followed by one line
`x y` per initially black cell. Headings 0 through 3 mean north, east,
south and west. North increases y. A goal starts with
`x y heading count` followed by `x y bit` for each protected cell.
Black is 1. White is 0.

The solver exits with status 0 after writing the first verified
improvement. Status 1 indicates an input or runtime error. Status 2
means the search did not find an improvement in the selected rectangle
and reports whether a node or time budget was reached. The Python
checker is specific to the included 137-to-135 example.
