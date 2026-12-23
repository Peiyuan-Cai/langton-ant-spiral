# Sharp bounds for synchronizing with the reference spiral

Let $a_X(i)$ be the turn at step $i$ from a finite set $X$ of black cells, with
the ant at the origin facing north. Write $G$ for Gundersen's 741-cell seed.
The convention is white turns right, black turns left, then flip and move.
Time zero precedes the first turn. The paper frame of $G$ places its head at
$(-8,40)$ facing north.

Suppose that $N=|X|$ and that two nonnegative integers $T,t$ satisfy

$$
a_X(T+j)=a_G(t+j)\qquad\text{for every }j\geq 0.
$$

Then $X$ has at least **731 black cells at time $T$**, and

$$
\boxed{2N+T\ \geq\ 1462.}
$$

The quantifiers allow arbitrary startup words and independent offsets, including
joins inside a lap. No pose or board equality at the join is assumed. Only the
infinite sequence of turns must agree. A seed with 173 black cells must wait at
least 1,116 steps for such a join. There is no upper bound here on $T$, so this
does not give a positive lower bound on the minimum seed size for arbitrary
counterexamples. Other infinite turn sequences are outside the hypothesis.

Both inequalities are sharp. The 731-cell example starts on the suffix at
$t=89$. A 730-cell example turns right twice before joining that same suffix.
Thus the smallest seed with $T=0$ has 731 cells, and the smallest with $T\leq 2$
has 730.

## Reproduce the checks

From the repository root, run the optional standard-library Python check and
the Lean proof.

```sh
python3 bounds/startup.py
cd lean
python3 make_suffix.py --check
lake build Suffix
lake env lean -j1 -s262144 --trust=0 -DautoImplicit=false Suffix.lean
lake env lean -j1 -s262144 --trust=0 --run Inventory.lean Suffix
lake env lean -j1 -s262144 --trust=0 --run KernelAudit.lean Suffix
```

The inventory reports 1,245 safe declarations across 38 local modules, including
891 theorems and no new logical axioms. The last command replays those
declarations in a fresh Lean kernel environment after the build. See the
[trust assumptions](../VERIFICATION.md#checks-after-compilation).

The first command can also write both examples in the paper frame with
`--examples local/suffix-examples`. The JSON fields `steps` and `k` refer to
the later checkpoint at the start of reference lap 1. The earlier join at
phase 89 is checked separately. The second Python program reproduces the
masks and the phase-89 data. Lean uses the checked-in files directly and
does not invoke either program.

The main declarations in [Suffix.lean](../lean/Suffix.lean) are
`Suffix.at_join`, `Suffix.startup_bound`, `Suffix.immediate_lower_bound` and
`Suffix.two_step_lower_bound`. The two matching upper bounds are in
[Upper.lean](../lean/Suffix/Upper.lean). The Python diagnostics below describe
the particular finite computations. Lean certifies the inequalities and
examples without relying on those diagnostics.

## Why an arbitrary matching path must contain the marked cells

At reference time $t$, mark sites that are black and will be read at some
step $i\geq t$. A subset suffices for a lower bound. Align the two head poses
by a translation and quarter-turn rotation. Identical turns preserve this
alignment at every step and flip corresponding sites simultaneously.
Any initial disagreement at a marked site would still be present at its
first future read, forcing different turns. Hence the transformed marked
sites all have to be black in the other board at time $T$.

The [coupling proof](../lean/Suffix/Coupling.lean) applies to all sites of
the infinite lattice. The finite bit masks below are certificates of marked
subsets and of short walks. Every use of a bit index for a move is checked.

## Required sites at all reference phases

We use the lap comparison and color equations in
[Gundersen's proof](https://hexagonmath.org/pdf/2612.04270v1)
as formalized in [Corner](../lean/Corner). Lap $k$ begins at
$c_k=64k^2+2424k$. Let $F_k$ be the set of sites read during this lap and
let $f$ add 2 to each negative coordinate and subtract 2 from each
nonnegative coordinate. Two facts suffice.

1. $z\in F_{k+1}$ exactly when $f(z)\in F_k$.
2. If $f(z)$ is black at $c_k$, then $z$ is black at $c_{k+1}$.

Consequently every inverse image of a marked site at the start of one lap
is marked at the start of the next. For each of the original 741 black
sites, some iterate $f^i(z)$ with $0\leq i\leq 6$ lies in $F_0$. The counts
by first such $i$ are $545,64,48,40,28,12,4$. The sets obtained by pulling
the 741 sites back through $f$ successively have sizes

| Lap | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| Marked cells | 741 | 773 | 805 | 837 | 869 |

Following one outward inverse image in each coordinate gives an injection
from any marked set to the next lap's marked sites. Thus 869 marks suffice
as a uniform witness at the start of every lap from lap 4 onward.

To move a set of marks back one step, insert the read site for an L and
erase it for an R. On an L the site has just been made white and cannot
already be marked, so the insertion adds one. An R removes at most one.
Going back along a known word therefore loses at most its gain
$\#R-\#L$. For blocks $B,A,V$ in Gundersen's lap decomposition the total
gains are $31,39,0$ and their largest suffix gains are $32,40,1$.
A concatenation of such blocks has largest suffix gain at most its total
gain plus one, since all total gains are nonnegative. Each lap contains
three $B$ blocks, one $A$ and copies of $V$, so its largest suffix gain is
at most $133$. Every phase of a lap $k\geq 3$ has at least
$869-133=736$ marks.

For the first three laps, start with the 837 marks at $c_3=7848$ and
apply the single-step rule in reverse. The three lap minima in this
sweep are 731, 763 and 795, each at offsets 89 and 108. In particular,
every reference phase has at least 731 required sites. This part uses
[Laps](../lean/Suffix/Laps.lean), [Base](../lean/Suffix/Base.lean),
[Weight](../lean/Suffix/Weight.lean) and [Sweeps](../lean/Suffix/Sweeps.lean).

## The universal growth estimate

On any interval of $n$ steps write $R,L$ for the two turn counts. Each of

```text
RRRRR    LRRRL    RLRRRRLRRRRLR
```

is impossible. Following the indicated relative path would read the starting
site exactly twice, with the same turn both times. A flip makes those turns
opposite.

These exclusions imply $R-3L\leq 6$. For a short hand proof, write the word as
$R^{a_0} L R^{a_1}\cdots L R^{a_L}$. All $a_i$ are at most four. In each
maximal group of positive $a_i$, the endpoints contribute at most two in
total to $\sum(a_i-3)$. Every interior index has $a_i\ne 3$ by the second
exclusion. Consecutive interior indices cannot both have value four, by
the third exclusion and the positive entries immediately outside that pair.
Thus the interior terms are at most one, never zero, and no two consecutive
ones occur. Their sum is at most one. Each group contributes at most three
and each zero separating groups contributes minus three. Hence
$\sum(a_i-3)\leq 3$ and $R-3L\leq 6$.

[Growth.lean](../lean/Suffix/Growth.lean) proves the same estimate by
checking a potential on the 20 proper prefixes of the forbidden words.
The all-white board attains six in the first 14 turns, `RRRRLRRRRLRRRR`.
If the black count rises from $b$ to $b'$ on that interval, then
$2(b'-b)=2(R-L)=n+R-3L\leq n+6$.

## Eliminating the six-unit slack

Suppose the last $j$ steps before the join have already been reversed.
Let $M$ be the marks now required at that earlier state, and put
$C=2|M|+j$. The growth estimate for the remaining $T-j$ steps gives

$$
2N+T\ \geq\ C-6.
$$

A node with $C\geq1468$ is therefore complete. If $C<1468$, the possibility
$T=j$ is covered directly by checking $C\geq1462$. For $T>j$ the previous
read site $q$ is one step behind the current pose. Undoing the preceding
turn gives these necessary conditions.

| Prior turn | Feasibility | Marks one step earlier |
|---|---|---|
| R | Always allowed by the marks | $M\setminus\{q\}$ |
| L | Only if $q\notin M$ | $M\cup\{q\}$ |

Allowing both turns at an unmarked site can include extra histories since
we discard any white requirements. This relaxation preserves every genuine
history. Exactly 28 reference phases in the sweep start below 734 marks.
Their reverse trees have 590 nodes in total and reach depth 16. Every node
passes the direct check or reaches the growth cutoff. The
[Lean checker](../lean/Suffix/Backward.lean) fails if the depth budget
expires without a cutoff, so no bound on $T$ is used.

## Equality witnesses

Keep exactly the marks from the sweep at time 89 and place the ant at
$(-17,38)$ facing west. This leaves 731 black sites. For the second example,
erase $(-16,39)$ and start at that site facing east. Two right turns bring
the ant to the first pose, with an extra black cell at $(-16,38)$.

Both paths match the remaining 2,399 letters of lap 0. At lap 1 their poses
match the reference. For each board take the coordinate differences in
color there, apply $f$ once, and close the resulting set under $f$. These
guards contain 141 and 147 sites respectively and avoid $F_0$. By lap
comparison no future read reaches a discrepancy. The checks in
[Phase89](../lean/Suffix/Phase89.lean), [PhaseRR](../lean/Suffix/PhaseRR.lean)
and [Upper](../lean/Suffix/Upper.lean) verify the entire infinite equality
for both examples.
