# A 271-cell start for the smallest legal pair

The target is the **entrance** of $W(-8,-8)$ in the [signed
grammar](../FRONTIER.md). At that entrance, 485 black sites are
unavoidable. Starting with 271 marks, the ant reaches this target after
4,349 turns. It then follows eight complete prescribed laps in 15,296
turns and reaches Gundersen's ordinary lap zero. This example illustrates
a constrained target. The smaller witnesses elsewhere in the project
allow other targets. These checks use the finite comparison theorem and
executable certificates. This input has no separate Lean target.

## Verify the whole history

From the repository root run

```sh
work=$(mktemp -d)
python3 bounds/signed/replay.py --save "$work/seed.json" --mask "$work/mask.txt"
```

The exported JSON has `steps=19645` and `x=y=0`. The verifier checks
every initial mark is read. It also checks the signed entrance, every
turn of all eight laps and the closed guard for the infinite continuation.
It repeats these checks on the first beam result and after every patch.

## Reproduce the reverse beam

```sh
g++ -O3 -std=c++17 -Wall -Wextra -Wpedantic bounds/signed/beam.cpp -o "$work/beam"
"$work/beam" "$work/mask.txt" "$work/candidate.in"
python3 bounds/signed/replay.py --compare "$work/candidate.in"
```

At the signed entrance prescribe the first read of every site reached
in the next eight laps. For all other sites use the ordinary future
footprint to decide whether their colors are required. Leave unseen
sites free. At a reverse step, the previous position is one unit behind
the current head. A known site forces the earlier color and heading. A
free site permits two choices. In either case its earlier color is then
known. Every remaining free site can be taken white when stopping.

The beam branches only at free sites. It follows each forced segment
to the next choice and keeps up to 1,000 states. Its heuristic score
uses the current count, changes at the original marked sites, the local
density and distance to a mark, and a small random term. Caps on repeated
poses and hashes of local patterns retain alternatives. The code resumes
at the chosen trial of a deterministic parameter sweep. The optimizer
has finite search limits and does not establish minimality.

The resulting path to the signed entrance is 3,205 turns long.
[choices.txt](choices.txt) gives all 301 free choices in reverse order
of time. Each bit is the earlier color, with 1 for black. Replaying
them recovers 306 black sites at $(-12,23)$ facing east.

## Replay the reductions

We adapted the [window optimizer](../../search/README.md) by setting
its protected sites to the future reads of the signed entrance, as
computed in the preceding section. All edits keep the initial pose
fixed. [edits.jsonl](edits.jsonl) lists the 53 accepted changes,
including intermediate increases. Its `steps` values measure time to
the signed entrance. The resulting 271-cell board is checked in the
same way as every intermediate board. The checks do not depend on
the optimizer, its random choices or any inference about what happens
after a finite simulation.
