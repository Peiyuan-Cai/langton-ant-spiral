# Directed edge counts and alternating line charges

Use east as positive $x$, north as positive $y$, and headings $0,1,2,3$
for north, east, south, west. White turns right and becomes black.
Black turns left and becomes white. All the identities here hold on
**every finite trajectory** of the two-color ant.

## The directed lattice

At a pose $P=(x,y,d)$, the quantity $x+y-d$ modulo two is invariant.
Consequently, all arrivals to a site are on the same axis. At some
sites the ant always arrives vertically and leaves horizontally. At
the other sites it does the reverse. This orients every edge of the
lattice once the starting parity is fixed.

Let $E(q,e)$ count outgoing traversals at site $q$ in direction $e$.
To recover the inputs, transfer each count to the other end of that
edge, add one at the initial pose, and subtract one at the final pose.
This counts the headings immediately **before turns**. There is no
turn at the final pose in this interval.

At a given site the two possible headings before a turn are $d,d+2$,
where $d$ is either 0 or 1. Let their input counts be $i,j$. Let $k$
be the output count along $d+1$, with the other output along $d-1$.
If $a$ is the number of arrivals along $d$ followed by R, then the
counts of all four input-turn pairs are

| Incoming heading | R | L |
|---|---:|---:|
| $d$ | $a$ | $i-a$ |
| $d+2$ | $j-k+a$ | $k-a$ |

The difference $R-L=4a+j-i-2k$ is also the final black indicator
minus the initial black indicator at that site. Its only possible
values are $-1,0,1$. Thus there is **at most one** integer $a$.
Residue 2 modulo four is impossible. A candidate must also have all
four counts nonnegative.

The counts leave a chronological problem. At each site its outgoing
turns must alternate, and the global walk must consume all the
specified edges. For example, from the origin heading north, the two
words `LLLLRRRR` and `RRRRLLLL` have the same endpoint, directed
edge counts and input-turn counts. Their minimum initial black
populations are four and two respectively. The shared sites $(0,0)$
and $(0,-1)$ have their first turn reversed. This is a local example
only. A future that reads either shared site distinguishes the two
end states.

## The circulation description

Two walks between the same poses have a finite integer circulation as
their difference of edge counts. Every unit square has a directed
boundary. Adjacent squares traverse their common edge in the same
direction and have opposite orientations as planar loops. Use
$\sigma_f=+1$ on clockwise faces and $-1$ on counterclockwise faces,
so following an oriented face contributes $\sigma_f$ to $R-L$ at
every corner.

The difference of edge counts is a sum of these directed face
boundaries with finitely supported integer coefficients $\mu_f$.
To see this, transfer the signed flow to usual Cartesian edge
orientations. Give the exterior faces height zero, then assign
integer face heights by integrating across edges, with the left face
higher than the right one by the signed edge flow. A dual circuit
around a vertex has sum zero by conservation. Every finite dual
circuit decomposes into such elementary circuits, proving consistency.
The heights give the coefficients of counterclockwise boundaries.
Negate the coefficients on clockwise faces to use the directed
boundaries above. Thus an oriented edge between faces $f,g$ changes
by $\mu_f+\mu_g$.

At a site $q$, insert those signed copies of the four incident face
turns into the old table. The row and column sums, when organized by
incoming and outgoing headings, are now correct. The remaining
freedom is to add an integer $\kappa$ to both R counts and subtract it
from both L counts. This changes $R-L$ by $4\kappa$. Therefore the
new black indicator change $r'(q)$ obeys

$$
r'(q)\equiv r(q)+\sum_{f\ni q}\sigma_f\mu_f\pmod 4.
$$

The unique possible correction and the nonnegativity tests give local
filters for changing a trajectory. They do not guarantee realizability.

## Endpoint formulas

Each incident face contributes to two adjacent sites in every row it
meets. Their alternating signs cancel. Hence the alternating sum of
black indicator changes on any row, modulo four, depends only on the
two endpoint poses. The same holds on columns.

There is a direct formula that avoids constructing any comparison path.
For a finite set $X$ write
$R_i(X)=\sum_{(x,i)\in X}(-1)^x$ and
$C_i(X)=\sum_{(i,y)\in X}(-1)^y$. For pose $P=(x,y,d)$ put

$$
P_i^r(P)=2[y\ge i]+[y=i]\big((-1)^x d-2[d\text{ even}]\big),
\qquad
P_i^c(P)=P_i^r(-y,x,d-1).
$$

If the starting and ending poses are $P,Q$ and the starting and
ending black sets are $X,Y$, then

$$
R_i(Y)-R_i(X)\equiv P_i^r(Q)-P_i^r(P)\pmod4,
$$

with an identical column formula using $C_i,P_i^c$. For a one-step
proof take the source row to be zero. The two parities of $x$, four
headings and two turns exhaust all possibilities. Check rows $-2$
through 2 directly. Outside them both potential values agree.
The change is $(-1)^x$ for R or $-(-1)^x$ for L on row zero and
vanishes on every other row. Sum over the steps, then rotate the
lattice counterclockwise for columns.

Run `python3 bounds/circulation.py` from the repository root to check
the eight-step example and the turn-count reconstruction. The one-step
potential calculation is included in
[charges.py](charges.py). See [the startup application](CHARGES.md)
for a way to use the charges without specifying the free terminal cells.
