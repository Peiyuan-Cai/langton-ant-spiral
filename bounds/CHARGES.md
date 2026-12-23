# Startup bounds from isolation and line charges

Suppose an ant starts with $N$ black sites, of which $I_0$ are
isolated. At time $T$ all subsequent turns agree with some suffix of
the specified spiral. Offsets are arbitrary. Put $S=11N+4I_0+5T$.

| Target | Every start | Additional bound for smaller starts | Charged bound, every start |
|---|---:|---:|---:|
| Any [signed rectangle](PERIOD.md) | $S\ge5532$ | $S\ge5700$ if $N\le472$ | $S+11N\ge5888$ |
| Gundersen's [original square](SHARP.md) | $S\ge8348$ | $S\ge8520$ if $N\le728$ | $S+11N\ge8896$ |

The first column of bounds is sharp. The two preliminary R turns at
offset 89 give $N=474$ or $730$, respectively, with $I_0=77$ in each
case. No sharpness is asserted for the other columns.

For example, $I_0\le N$ gives $3N+T\ge1140$ for a smaller signed
start and $3N+T\ge1704$ for a smaller original-square start. At
$N=126$ these require at least 762 and 1,326 steps respectively.
At $N=10$ the charged inequalities strengthen the two lower bounds
to 1,126 and 1,728 steps. These are restrictions on the length of the
startup. They do not exclude small populations with long transients,
or address targets outside this grammar.

## 1. What happens to free terminal sites?

Align the two matching poses by a translation and a quarter-turn
rotation. All sites read in the prescribed infinite future are fixed
at the cut by their first reads. Let $D$ be the required black sites,
$F$ the additional black sites outside that future, and $Y=D\cup F$
the actual black set there.

For a board $Z$ write $H(Z)=11|Z|+4I(Z)$. We use the
[isolation interval theorem](isolation/README.md), which bounds the
increase of $H$ over $t$ steps by $5t+40$.

Let $J$ be the isolated members of $D$, and $d(q)$ the number of
their four-neighbor contacts with $q$. A member of $J$ can lose its
isolation only through a neighbor in $F$. Ignoring new isolated sites
and permitting repeated charges for a loss gives

$$
H(Y)\ge H(D)+\sum_{q\in F} w(q),\qquad w(q)=11-4d(q).
$$

A scalar lower bound $h$ adds every negative $w(q)$ on a free site to
$H(D)$. This is at least as strong as allowing every site as a possible
addition. The computation only needs the neighbors of $J$.

## 2. Charging the initial marks

We now bound $H(Y)+11N$. The [line identities](CIRCULATION.md) hold
for every duration and every initial board $X$. For a candidate start
pose $P$ and cut pose $Q$, define on each row

$$
b_i=R_i(D)-P_i^r(Q)+P_i^r(P)\pmod4.
$$

The unknowns satisfy $R_i(X)\equiv b_i+R_i(F)\pmod4$.
Each initial mark contributes one signed unit. A free terminal
mark of price 11 also contributes one signed unit. If only these
regular-price units were allowed, satisfying a residual charge $r$
would cost at least $11\min(r,4-r)$ for $0\le r<4$.

Start a four-entry table at $(0,11,22,11)$. For each free neighbor
$q=(a,i)$ of $J$, put $\varepsilon=(-1)^a$ and update simultaneously

$$
L_{\mathrm{new}}(r)=
\min\{L(r),\ w(q)+L((r+\varepsilon)\bmod4)\}.
$$

This either omits $q$ or uses it once as a free terminal mark.
It also works for negative prices. The sum of the final entries
$L_i(b_i)$ over rows bounds $11N+\sum_{q\in F}w(q)$ from below.
Each actual choice of the discounted sites is tested. After they
are fixed, unrestricted regular-price units can only relax the
remaining conditions.

Repeat for columns by rotating the configuration. For the same
initial pose take the **larger** of the two bounds, avoiding any
double count. Minimize this maximum over initial poses and add
$H(D)$ to obtain $g$, a lower bound for $H(Y)+11N$.

### Minimizing over every initial pose

The value $m=x+y-d$ modulo two is fixed by $Q$. For a given
initial heading $d$ and parity of the initial ordinate $y$, the
abscissa parity is $m+d-y$ modulo two. Within that class the row
sum depends only on $y$ and the column sum only on $x$. Their minima
are independently attainable as numerical bounds, so the minimum
of their maximum is the maximum of their minima. There are eight
classes.

For the row calculation take the finite interval spanning the
ordinate of $Q$, all rows of $D$ and all rows with discounted sites.
Include two further rows on each end. A proposed initial ordinate
outside this interval may be moved two units toward it until it is
inside. At these extreme rows the table has no discounts and the
required set is empty. The special row of the initial pose keeps
the same correction and the same parity. Two intervening rows of
residue 2 and cost 22 each are removed from the separating interval.
Thus the row minimum is attained inside the enlarged range. The
column calculation is identical. The checker sweeps the possible
ordinates with a prefix sum for the rows below the start and a
suffix sum for the rows above it.

## 3. Reverse verification

At reverse depth $k$ the current pose is at time $T-k$. Its prescribed
future includes the reversed steps already chosen, so their sites are
also fixed. The scalar and charged bounds above apply at this pose.
The interval theorem gives

$$
S\ge h+5k-40,\qquad S+11N\ge g+5k-40.
$$

Stop a bound whenever it passes its target. Otherwise first test the
possibility that the trajectory starts at the current node. Then
$S\ge h+5k$ and $S+11N\ge h+11|D|+5k$. The smaller-start test can be
skipped at such an endpoint when $|D|$ already exceeds the stated
population cutoff. In this case earlier histories are still explored.

To take one more backward step, a required black site forces R,
a required white site forces L and a free site allows both. Undo
the turn and update its demand. The test exhausts legal
predecessors. Any direct match at $T=0$ is checked separately.
For $T>0$ a cut with the same preceding turn slides earlier,
decreasing $S$ by five while preserving the initial board. By the
[release criterion](RELEASE.md) it suffices to explore lap entrances
and offsets immediately following a release, forcing the opposite
turn at those positive offsets.

In the signed case a lap with $s=u+v\ge4$ has
$|D|\ge475+16s\ge539$ at every phase. Hence $11|D|\ge5888+40$.
In the original case all laps from index three have
$|D|\ge731+32\cdot3=827$, giving $11|D|\ge8896+40$.
The remaining finite tests cover ten signed laps and three original
laps. The largest reverse depth is 43 in the signed case and 44 for
the original. This limits the calculation, with no assumption on $T$.

## Reproduction

From the repository root run

```sh
python3 bounds/circulation.py
python3 bounds/charges.py
```

Use `--only signed` or `--only original` to run a single family.
The bounds combine the Lean interval inequality, the signed first-read
description and the finite Python tests. These new line-charge and
reverse-tree computations are separate from the Lean proof.
