# Eight edits of the 126-cell flat seed

Start with [the flat seed](../rectangles/flat/seed.json). Keep its pose
$(18,-3)$ east and independently select any of the eight edits below.
An edit toggles all its listed sites. Two toggles of one site cancel.
Let $b_i$ indicate whether edit $i$ was selected.

The 256 resulting boards are distinct. **Exactly 144 follow the
nonperiodic flat spiral**, and the other 112 reach the standard
104-step highway. The complete test for the spiral is

$$b_0\le b_6,\qquad b_3\le b_4.$$

| Bit | Sites to toggle | Change in checkpoint time |
|---:|---|---:|
| 0 | (9,6), (9,7), (10,1), (10,7), (12,−1), (14,1) | +80 |
| 1 | (11,10), (13,10) | −8 |
| 2 | (−11,15), (−9,15) | +36 |
| 3 | (−14,1), (−12,3), (−10,2), (−9,2) | +180 |
| 4 | (−17,12), (−15,12), (−15,14), (−11,11) | +32 |
| 5 | (0,21), (2,21) | +12 |
| 6 | (9,6), (9,7), (10,−3), (10,1), (10,7), (12,−4), (12,1), (13,−2) | −112 |
| 7 | (13,13), (13,15) | −8 |

The population is $126+4b_0(1-b_6)$. Each admissible pair
$(b_0,b_6)$ and $(b_3,b_4)$ has three choices. The other four
bits are free, giving $3\cdot3\cdot16=144$ spiral boards, all with
126 marks. Among the highway boards 48 have 126 marks and 64 have 130.

## Timing

The common checkpoint is the signed entrance $(-2,-4)$, with the
ant at $(-4,32)$ north. For every spiral board the exact checkpoint
time is

$$
t=14221+80b_0-8b_1+36b_2+180b_3+32b_4+12b_5-112b_6-8b_7.
$$

The range is 14,093 to 14,481 steps. The [earliest signed match](RELEASE.md)
is always 1,063 steps earlier, at representative offset 6,073 in
class $d=2$. The ordinary entrance $(2,0)$ follows the checkpoint
by 9,184 steps. The exported JSON files use this ordinary entrance.

Both the two implications and the additive delay formula are
finite results for these eight edits. The verifier checks every
combination directly, including all interactions of the edits.

## Verification

For a spiral candidate, replay from the edited board to the signed
pose. Check that every discrepancy from the prescribed demand lies
outside all remaining read sites. Then replay the four intervening
signed laps and apply the ordinary infinite guard. The common
suffix is nonperiodic by the rectangular construction.

For a highway candidate, independently simulate the blank ant and
check its 104-turn block beginning at time 10,088. Verify that the
word has least period 104. Accept only a cyclic shift of that word
with the same initial and final headings and displacement
$w=(\pm2,\pm2)$. If $F$ is the footprint of the block and $X,Y$ are
its endpoint boards in chronological order, require

$$
\big(Y\mathbin{\triangle}(X+w)\big)
\cap\bigcup_{n\ge1}(F+nw)=\varnothing.
$$

The next block has exactly the translated reads, and induction gives
all future blocks. This is the [parallel-line guard](one/README.md).
The latest highway witness among the 112 boards begins at step 75,296.
Every board passes an infinite guard. Hitting the simulation ceiling
without one would fail the calculation.

## Reproduction

Run the standard-library Python checker from the repository root.

```sh
work=$(mktemp -d)
python3 bounds/flat_family.py --seed rectangles/flat/seed.json \
  --table "$work/outcomes.csv" --save "$work/spirals"
python3 bounds/rect_release.py --seed "$work/spirals/flat-00.json"
```

The CSV mask is the integer $\sum_i 2^i b_i$. Filenames use the same
mask in hexadecimal. Omit `--table` and `--save` to run without
writing any files. This is an executable finite proof using the
two infinite guards. It does not bound the population of boards
outside the family.
