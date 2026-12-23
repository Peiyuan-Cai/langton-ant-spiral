# Counting isolated black sites

An isolated black site has no black neighbor immediately north, east,
south or west. Let $B(t)$ count all black sites and let $I(t)$ count the
isolated ones. The following estimate applies to **every finite initial
board and every interval** of the standard two-color ant, regardless of
its eventual behavior. Define $H(t)=11B(t)+4I(t)$. Then

$$H(t+n)\le H(t)+5n+40.$$

In particular, if $N=B(0)$, then

$$11B(n)\le 5n+11N+4I(0)+40\le 5n+15N+40.$$

For each fixed start the upper bound on the asymptotic growth rate of the
population is $5/11$. This improves the coefficient $1/2$ in the
[turn-only argument](../SHARP.md). We have no matching construction for
the rate. **The additive constant 40 is sharp** for the displayed
coefficients. Starting on an empty board gives ten black cells and no
isolated ones at step 14, so $H(14)-5\cdot14=40$.

## Why an isolation count helps

A right turn adds one black site. A left turn removes one. A white run
that builds a row of adjacent marks also consumes opportunities for
isolation. The extra term keeps track of that dependence. For a block
of $m$ steps with $R$ right turns and $L$ left turns the exact excess is

$$\frac{\Delta H-5m}{2}=3R-8L+2\Delta I.$$

Here is a finite way to bound this score. Fix a short suffix $p$ of the
known past and a candidate next block $w$. Normalize the pose before $p$
to the origin facing north. The letters fix all positions visited in
$p w$ and the colors observed there. Two consecutive reads of one site
must alternate. If they do, each visited site has a determined color at
the beginning and end of $w$. Every other site is unchanged.

Only a site that changes color, or a neighbor of such a site, can change
its isolation status. For each of these finitely many centers take the
largest change of its isolation indicator over all assignments to the
unknown colors in its five-site cross. The assignment at the two endpoints
must be the same for each unknown site. Different crosses may choose
incompatible maxima. Their sum still bounds the true change from above.

For example, a center initially isolated can contribute $-1$ if the
block forces it to become white. Such negative contributions are essential
when bounding a long string of right turns.

## From short checks to arbitrary time

The [table](isolation.py) assigns a nonnegative allowance $A(p)$ to each of
26 suffixes, with $A(\varnothing)=20$. The assertion for $p$ is that any
finite continuation after this suffix has excess at most $A(p)$. A tree
starts with the two possible next turns. It takes one of three actions.

1. Discard an impossible history by naming a site whose reads fail to alternate.
2. Stop at a nonempty block $w$ if the bound on its score plus $A(q)$
   is at most $A(p)$ for some listed suffix $q$ of $pw$.
3. Check the score bound if the interval ends here. Then extend by both
   possible letters.

A stopped branch invokes the assertion for a shorter continuation after
$q$. Strong induction on the remaining length proves all assertions
simultaneously. The empty suffix works at any time, giving twice 20 as
the final allowance. The forest has 40 impossible leaves, 168 stops
and 156 branching nodes. No branch reads more than 11 new letters.

The [Lean statement](../../lean/Isolation.lean) includes the interval
estimate, both population estimates and the equality example.
[Change](../../lean/Isolation/Change.lean) and
[Count](../../lean/Isolation/Count.lean) prove the isolation estimate on
one block. [Weight](../../lean/Isolation/Weight.lean) relates it to the
population. [Sound](../../lean/Isolation/Sound.lean) proves the induction
for any passing table. [Table](../../lean/Isolation/Table.lean) is checked
in the kernel. Its generator only supplies proposed certificates.

## A sharp weighted startup inequality

Now impose the extra hypothesis from [the square synchronization
problem](../SHARP.md). After $T$ steps, all subsequent turns must agree
with Gundersen's original spiral starting at some reference time $t$.
Write $I=I(0)$. For arbitrary $t,T$,

$$\boxed{11N+4I+5T\ge 8348.}$$

The [two-right-turn witness](../SHARP.md#equality-witnesses) attains
equality with $N=730$, $I=77$ and $T=2$. Since $I\le N$, this gives
$3N+T\ge 1670$ after rounding. The earlier $2N+T\ge1462$ still gives
the better count-only bound for large $N$. A hypothetical 140-cell
start matching the square must take at least 1,250 steps. Neither
inequality excludes a smaller start with a longer transient. Other
infinite turn sequences are outside the hypothesis.

The weighted startup result uses the Lean interval theorem and a
separate finite calculation in [score.py](score.py). The following
argument specifies what that calculation proves.

### Required black cells

For a set $D$ of required black sites let $J$ be its isolated sites.
Aligning two poses by a rotation and translation preserves these counts.
For any board $Y\supseteq D$, a site in $J$ can lose its isolation only
by acquiring an extra black neighbor. Let $d(q)$ count neighbors of $q$
in $J$. Each added site costs 11 but can remove at most $4d(q)$ from the
isolation term. Ignoring newly isolated sites and allowing simultaneous
removals to count a loss more than once gives

$$H(Y)\ge h(D)=11|D|+4|J|-\sum_{q:\ d(q)\ge3}(4d(q)-11).$$

Only neighbors of $J$ enter the sum. This estimate permits arbitrary
additional marks without enumerating their positions.

For a join in any lap after lap zero, the
[direct bound](../DIRECT.md) already forces $731+32k\ge763$ marks at
lap index $k\ge1$. Hence $H(T)\ge8393$, above $8348+40$.
For lap zero, start with the 773 required black sites at the next lap
boundary and scan backward. At each site read, insert it for L and
erase it for R. Corresponding sites have the same color by their first
future read. The resulting sets give valid required marks at all 2,488
phases, as in the [square proof](../SHARP.md).

### Backward search with a stopping test

At depth $d\le T$ the current time of the matching ant is $T-d$.
If $h(D)+5d\ge8348+40$, apply the interval estimate to the first
$T-d$ steps. This proves the desired inequality for every earlier
history at that node. Otherwise check $h(D)+5d\ge8348$ in case the
trajectory starts here. To cover longer histories, the preceding site
$q$ is one unit behind the current head.

* A right turn had a white predecessor at $q$. Pass $D\setminus\{q\}$
  to the preceding pose.
* A left turn would leave $q$ white and is impossible if $q\in D$.
  Otherwise pass $D\cup\{q\}$ to its preceding pose.

Every real history is represented, even though some additional branches
can be impossible. The program uses $11|D|$ as a cheaper lower estimate
when it already passes the stopping test. It explores 46 root phases
and 2,620 nodes to maximum depth 23. An unresolved node is a test
failure. The search depth places no restriction on $T$.

## Reproduce

From the repository root run

```sh
python3 bounds/isolation/isolation.py
python3 bounds/isolation/cert.py --check
python3 bounds/isolation/score.py
cd lean
lake build Isolation
lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 Isolation.lean
lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 --run Inventory.lean Isolation
lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 --run KernelAudit.lean Isolation
```

The first command evaluates the suffix table independently. The second
checks that the generated proof trees match the files. The third checks
the weighted startup argument. The Lean commands apply to the universal
interval theorem and its equality example.
