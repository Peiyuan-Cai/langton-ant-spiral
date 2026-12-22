# Deleting up to three marks from the 126-mark board

Fix the initial ant at $(18,-3)$ facing east. Of the 126 marked cells in
`ce126.in`, erase any one, two or three. **Every one of the 333,501
resulting boards enters the standard period-104 highway.** Each certified
block is a cyclic shift of the exact 104 letters in [`Ant.w`](../../lean/Challenge.lean). The checker uses the original heading and integer coordinates. White turns right,
black turns left, and the old cell flips before the ant leaves it.

| Erased | Cases | Southwest | Northwest | Southeast | Northeast | Latest certified block start |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 126 | 29 | 22 | 29 | 46 | 61,360 |
| 2 | 7,875 | 1,893 | 1,191 | 1,732 | 3,059 | 91,416 |
| 3 | 325,500 | 76,278 | 51,265 | 70,752 | 127,205 | 249,184 |

The latest certificate among the triples erases $(-16,-5)$, $(4,15)$
and $(-13,21)$. Starts in the table are multiples of 104. A highway
can begin earlier than its first certified block.

Consequently no cheaper counterexample at this pose differs from
`ce126.in` in at most two initial colors. Any cheaper board differing
in exactly three colors would have to remove two marks and add one
elsewhere. This local computation leaves those moves open, as well as
other poses and all larger changes. It gives no global minimum.

## Why one block proves an infinite highway

Write $B$ for the set of black cells before one block of 104 steps,
$C$ for the set afterward and $F$ for the block's set of departure
sites. Require the original heading at the end and displacement
$v=(\pm 2,\pm 2)$. The additional test is

$$
C(q+kv)=B(q+(k-1)v)
\qquad(q\in F,\; k=1,2,\ldots),
$$

where each set is viewed as its indicator function. In other words
$C$ agrees with the translated board $B+v$ at every site in the
forward copies of the block. At the first step of the next block the
head has also translated by $v$. Thus each of its reads matches that
of the first block, including all repeated reads, since both boards
undergo the same flips at corresponding sites. The resulting board
then agrees with $C+v$ on every remaining forward copy. By the same
test translated by $v$, it agrees with $B+2v$ on those copies.
Induction proves that the turns and displacements repeat forever.

Both boards have finite support. The C++ checker walks each tested ray
until it leaves a square containing both boards. Since the ray starts
inside and both coordinates change monotonically, later tests compare
two white cells. Board size is checked before each block using the
bound of 52 moves per axis. A trajectory approaching an edge restarts
on a larger grid. Any exhausted space or time budget counts as unresolved.

The period is primitive. Any shorter eventual period of a repeating
104-letter word would give a proper period dividing 104, by taking the
greatest common divisor. Suppose one block consists of $m>1$ repeats
of the shorter word. If one repeat rotates the ant by a nonzero
quarter-turn multiple, summing the rotated displacements gives zero
because the full heading returns. Otherwise the full displacement
is $m$ times an integer vector. It follows that $m=2$. But 52 steps
include 26 moves on each axis, so their two displacement coordinates
are even. They cannot both have magnitude one.

## Reproduction

Run from this directory with C++20 and Python 3. The first header
field of `ce126.in` is the original board's comparison time, which the
deletion checker ignores. The remaining fields are $x$, $y$, heading
and mark count, followed by coordinate pairs in a fixed order.

```sh
work=$(mktemp -d)
c++ -std=c++20 -O3 -march=native check_delete.cpp -o "$work/check_delete"
for n in 1 2 3
do
    "$work/check_delete" ce126.in "$n" 4800 "$work/$n.ledger" > "$work/$n.json" || exit 1
done
sha256sum "$work"/*.ledger
python3 -B verify_witnesses.py "$work" 1
python3 -B verify_witnesses.py "$work" 2 3 --stride 2301
```

The C++ survey checks every trajectory. The Python audit checks that
the ledger has exactly the expected subsets and totals, and independently
replays the selected rows with unbounded integer coordinates. Its
alternative proof intersects $C\mathbin{\triangle}(B+v)$ with the
translated footprint rays using a line index and parity. It tests all
proper divisors of 104 explicitly and compares the letters with the standard word. The commands above replay all 126
singles, six pairs and 144 triples, including each longest witness.
Omit `--stride 2301` for the substantially longer full Python replay.
The computation is separate from the Lean proofs of the original
counterexample.

The checker reports the counts in `results.json`. Ledger rows list the
zero-based indices of the erased marks, the block start time, starting
$x,y$, heading, and displacement. Expected SHA-256 digests in order
are

```text
6a12604ea6d99e6fcc4a06e1472905cc5f538dc8e7b27868df0160fe8be2e770
e4c7e3de552c96dda9e96d6ace4c9e27dbf9cdae5459815116aa3cb7ae0e7b4d
b4f31eb84e04444cb0763281088e0e3932011fbfac7816c553a0b2bf79e88519
```
