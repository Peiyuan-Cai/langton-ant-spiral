# What happens if we delete a few cells?

Keep the [173-cell board](../seed.json), starting point $(25,7)$ and northward heading. Delete exactly one, two or three of its initially black cells. Make no additions. **Every one of the 863,097 resulting boards eventually follows the standard 104-step highway.**

| Deleted | Boards tested | Uncertified | Latest certificate time |
|---:|---:|---:|---:|
| 1 | 173 | 0 | 112,771 |
| 2 | 14,878 | 0 | 145,413 |
| 3 | 848,046 | 0 | 233,514 |

The times are when the checker found a proof of entry. Actual entry can be earlier. This finite result concerns deletions from one specified set. It leaves open replacements that add a mark, larger deletions, and arbitrary other starting boards. This check is separate from the Lean theorem for the original seed.

## Reproduce

Run from the repository root with Python 3 and a C++17 compiler.

```sh
work=$(mktemp -d)
python3 search/boards.py --prepare "$work"
g++ -O3 -std=c++17 -Wall -Wextra -Wpedantic bounds/deletions.cpp -o "$work/deletions"
"$work/deletions" "$work/173.in" lean/Challenge.lean 3 250000
```

The checker returns a nonzero status on any uncovered case. The last argument is a search budget for finding a certificate. A timeout or a boundary failure is counted as uncertified.

## Why a successful check covers infinitely many steps

[The checker](deletions.cpp) starts with a fixed pattern $B$ of 17 black cells, the ant at the origin facing north. A 104-step replay verifies the 104 letters in [Challenge.lean](../lean/Challenge.lean) cyclically shifted by 24, the displacement $v=(-2,-2)$ and the return to north. Let $F$ be the 43 distinct sites read during the replay. The only sites needed for repetition are

$$
C=\bigcup_{j\ge0}(F+jv).
$$

Write $B'$ for the board after 104 updates. The program checks that $B$ and $B'-v$ agree on $C$ by testing the finite symmetric difference against the rays. If any other current board agrees with $B$ on $C$ in its local frame, the first 104 moves and flips match. Afterwards it agrees with $B'$ on $C$. Since $C+v\subseteq C$, shifting the origin to the new pose gives agreement with $B$ on $C$ again. This proves infinite repetition by induction.

For each deletion, the program simulates on a finite array with explicit margins. A short turn suffix is used only to decide when to try the certificate. The decisive test compares all sites in the first footprint, then checks every ray of the rotated, translated corridor for additional black cells. All marks and flips up to that time are inside the array. The unrepresented exterior is white. Straight rays cannot re-enter the array after leaving it.

Two versions of the checker returned the same counts and latest certificate times. The released checker also reads the exact challenge word and tests the displacement and corridor identity before enumerating the subsets.
