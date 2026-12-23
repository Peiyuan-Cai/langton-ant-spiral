# Exact cost of starting on a reference suffix

Let $a$ be the turn sequence of Gundersen's 741-cell ant. Time $t$ is after $t$ moves and before reading the cell for turn $a(t)$. Let $m(t)$ be the least number of black cells needed to produce the infinite suffix $a(t),a(t+1),\dots$ from the very first turn, allowing translation and rotation. In lap $k$, starting at $t_k=64k^2+2424k$, its minimum is $731+32k$, attained exactly at $t_k+89$ and $t_k+108$. This is a bound for immediate suffixes only. It places no such restriction on a seed with a preliminary transient or a different type of counterexample.

## First reads

Normalize the new initial pose to the reference pose at $t$. Identical turns determine identical positions. At each future read site the first read fixes its required initial color. Conversely these colors suffice by induction on steps. Thus the unique minimum board $R_t$ consists of the black cells at $t$ that are read at some $u\ge t$. All other black cells $H_t$ at this time remain black and unread forever, so $H_t$ is increasing.

## Lap boundaries

Use the partner map $f$ of [Gundersen, Sections 2–4](https://hexagonmath.org/pdf/2612.04270v1), adding two to each negative coordinate and subtracting two from each nonnegative coordinate. Put $E(U)=f^{-1}(U)$. By Theorem 1 and Lemma 2 the read footprint of each lap is the inverse image of the preceding footprint. The same holds for the union of all future lap footprints. Equation (4) and Lemma 3 state that the lap-start boards satisfy $S_{k+1}=E(S_k)\sqcup D$, where $D$ is never read after lap 0. Intersecting the two recursions gives $R_{t_{k+1}}=E(R_{t_k})$.

For each initial black cell $z$, the first $j$ with $f^j(z)$ in the lap-0 footprint is its first lap of use. The counts for laps 0 through 6 are $545,64,48,40,28,12,4$, accounting for all 741 cells. Hence $R_{t_k}=E^k(S_0)$. Outside $I=\{-2,-1,0,1\}$ a scalar has one preimage farther out. Inside $I$ it has one preimage inside and one outside, hence $k+1$ preimages after $k$ iterations. In the initial board 709 sites have neither coordinate in $I$, 16 have only the first and 16 only the second. Consequently $m(t_k)=741+32k$.

## Last visits inside a lap

Expanding the disjoint board recursion yields $H_{t_k}=\bigsqcup_{j<k}E^j(D)$. Exactly $E^k(D)$ is added during lap $k$. Both coordinates of each $d\in D$ have absolute value at least 6. Its sole $k$-fold preimage is $d_k=d+k\sigma_q$ where $\sigma_q$ is the outward corner shift of two in each coordinate. This cell joins $H$ immediately after its last read in lap $k$.

The checker classifies **every** visit to $D$ in lap 0 by the quadrant of its cell, ordered NW, SW, SE, NE. There are $33,33,33,45$ visits in the corresponding corner and $0,4,4,4$ in the last connector immediately preceding that corner. Every last visit is inside its own corner, with $23,23,23,31$ distinct sites. Each corner translates by $k\sigma_q$ from lap 0 to lap $k$. So does its preceding last connector, whose end pose is the entry pose of that corner. Thus every listed visit is carried to the same local offset, preserving order. Lemma 2 gives identical per-site turn lists $T_k(d_k)=T_0(d)$, whose equal lengths exclude extra visits. This proves that every last-visit offset remains valid for all $k$.

Within a block the change in $m$ after $s$ moves is the number of right turns minus left turns minus new permanently unread black cells, all counted at zero-based offsets strictly below $s$. For each corner this profile has minimum $-10$ at exactly $89,108$, maximum $13$ and net change $8$. Every 32-step connector has minimum $-1$, maximum $3$ and net change $0$. The four corners start $0,8,16,24$ above the lap-start count. Thus only the first corner attains the lap minimum, as claimed.

## Witnesses and a second check

At $t=89$ there are 744 black cells and precisely 13 can be deleted. At $t=108$ the counts are 747 and 16. The checker verifies both deletions against the entire remaining lap **including** the next read and all later laps via the forward orbit of $f$ starting at $f(z)$. As a separate check it uses finite future reads up to $t_{10}$ to give lower bounds of 731, 763, 795 for the first three lap minima. All later laps have at least $741+132k-1-100(k+1)\ge736$ required black cells, since the total drops by at most one below its lap-start value and at most $100(k+1)$ black cells are permanently unread during lap $k$.

From the repository root run `python3 bounds/check.py sources/gundersen741.txt`. The optional `--witness phase89.json` exports a minimal suffix seed. This is a mathematical proof with finite Python checks, separate from the Lean certificate for the smaller seed with a transient.
