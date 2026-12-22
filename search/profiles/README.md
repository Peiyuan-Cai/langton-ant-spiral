# Reducing 143 marks to 142 by local trajectory profiles

The text board format uses paper coordinates. A header gives the joining
time, initial x and y, heading (zero means north), and mark count. The
remaining lines give the initially black cells in any order.

## Short independent replay

Run these commands from the repository root with Python 3 and the standard library.

```sh
w=$(mktemp -d)
p=search/profiles
python3 search/boards.py --prepare "$w"
python3 records/check.py --export "$w"
python3 "$p/replay142.py" "$w/741.in" "$w/143.in" "$w/rebuilt142.in"
cmp "$w/rebuilt142.in" "$w/142.in"
```

The reference is Gundersen's square spiral. The checker simulates the
2,488-step reference read footprint. It also simulates each candidate from
(19, 1), facing north, up to the stated joining time. The required pose is
(−8, 40), facing north. All differences from the reference at the join,
closed under simultaneously folding both coordinates, must avoid the
footprint. The fold sends a negative coordinate to its value plus two and
a nonnegative coordinate to its value minus two. This finite check uses
the reference spiral theorem.

| Change | Initial marks | Steps to join | Closure size | Unread marks |
| --- | ---: | ---: | ---: | ---: |
| Original | 143 | 21,430 | 2,092 | 0 |
| Shift one mark by two | 143 | 21,262 | 2,099 | 0 |
| Add one temporary mark | 144 | 21,262 | 2,098 | 0 |
| Move three marks | 144 | 20,818 | 2,101 | 0 |
| Replace four with two | 142 | 20,978 | 2,105 | 0 |

The first shift moves (−5, −11) to (−5, −9). The last change replaces the
four marked sites (−19, −6), (−18, −5), (−17, −5), (−16, −5) with
(−19, −7), (−16, −6). The complete change list is in `replay142.py`.
The final initial board differs from the 143-mark parent at nine sites.
All 142 marks have been read by step 15,726.

## Replaying the search

```sh
g++ -std=c++17 -O3 -march=native "$p/profile.cpp" -o "$w/profile"
"$w/profile" "$w/741.in" "$w/143.in" 0 "$w/found" 8799 942852 6 28100 "$p/updated143.arc"
cmp "$w/found142.in" "$w/142.in"
```

The original search used GCC 14.2.0, a limit of 12,100 iterations, and
stopped at the first strict improvement on iteration 8,799. The seed bank
`updated143.arc` contains 459 replayable XOR masks. The SHA-256 of that
file is `940ef887f2a4d37be909cac9b044814fb85413385a3846731f483754e6b481f1`.
The successful chain uses bank row 6, followed by nodes 2,423, 14,484
and 14,574 in search order. Different compilers may change search order.
The short replay above is independent of the random generator and bank.

The search stores a separate collection of local trajectory profiles at
each initially marked site of the parent. A profile hashes the initial
colors and the sequence of arrival directions at each cell in a 7 by 7
square. An inexpensive board is kept for each observed local profile.
Selection favors profiles that have received fewer trials and profiles
that lost an original mark at low extra cost. A trial searches several
patches around the selected site or a nearby mark. It branches on the
first read of each editable cell, with optional conditions on which read
must change first. Exterior excursions that share cells retain their
relative order. Unneeded exterior visits can be released for new motion.
Sometimes an initial set of exterior excursions can be removed as well,
with the first retained color charged to each affected cell. Hashes and
sampling guide the search only. Each saved board is replayed against the
full protected footprint. This search does not establish optimality.

## Rectangular targets

The common [patch solver](patch.hpp) also accepts an explicit finite goal for a signed rectangle. See the [137-cell search](../../rectangles/narrow/README.md#repeat-the-search-after-row-47) for the goal format in use, an example of [changing the starting pose](launch.cpp) and the saved search archives.
