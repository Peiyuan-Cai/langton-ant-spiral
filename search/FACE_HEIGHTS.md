# Face circulations in a change of route

Compare two finite ant walks with the same initial and final poses, including both headings. The walks can have different lengths and different initial boards. Write $\Delta$ for the second value minus the first. These identities are necessary conditions on such a replacement. They do not settle whether all the visits can be made in the prescribed order.

## An integer representation

Regard the cell centres as vertices and label a unit face by its lower left vertex. Let $m_e$ count traversals of an edge. Let $t_{v,f}$ count turns at vertex $v$ using the corner of face $f$, where the initial heading gives the virtual incoming edge of the first turn. Let $D_v$ be the final black indicator minus the initial one. Equivalently it is the number of right turns minus the number of left turns at $v$.

Both the axis of the heading and the parity of the vertex change on each step. Thus each vertex has a fixed incoming axis and the other axis is outgoing. Each edge has a fixed direction. Each face is oriented entirely clockwise or entirely counterclockwise. Put $\varepsilon_f=1$ in the clockwise case and $-1$ otherwise. Neighbours have opposite signs.

There are unique finitely supported integers $H_f$ on faces and integers $z_v$ on vertices such that

$$
\begin{aligned}
\Delta m_e &= \varepsilon_f H_f+\varepsilon_g H_g &&(e\text{ separates }f,g),\\
\Delta t_{v,f}&=\varepsilon_f(H_f+z_v),\\
\Delta D_v&=\sum_{f\ni v} H_f+4z_v,\\
\Delta T&=4\sum_f\varepsilon_f H_f.
\end{aligned}
$$

**Proof.** Give east and north positive signs. The difference flow $J$ has zero divergence because the endpoints cancel. Write $J_x(x,y),J_y(x,y)$ for the signed flows on the edges east and north of $(x,y)$. Define

$$
H(x,y)=-\sum_{j\le y}J_x(x,j).
$$

Summing the divergence to the left of a vertical cut shows that its total crossing flow vanishes. Thus $H$ has finite support. Its horizontal edge equation is $J_x(x,y)=H(x,y-1)-H(x,y)$. Summing zero divergence from below gives $J_y(x,y)=H(x,y)-H(x-1,y)$. These are the clockwise elementary face circulations. Returning to the fixed direction of each edge gives the first displayed identity. The finite support condition also gives uniqueness.

At a vertex, the sum of the two turn counts adjacent to an outgoing edge counts that edge. For an incoming edge the virtual initial arrival and the actual final arrival give corrections which cancel between paths with the same endpoint poses. It follows that the four residuals $\Delta t_{v,f}-\varepsilon_f H_f$ around a vertex alternate in sign. They are precisely $\varepsilon_f z_v$. Right turns use clockwise faces. Summing with signs gives the third identity, and summing all turns without signs gives the fourth.

## Consequences for a search

Given a proposed $H$, compute $A_v=D_v+\sum_{f\ni v}H_f$.

- If $A_v$ is 2 modulo four, the proposal is impossible. Otherwise it selects a unique $D'_v\in\{-1,0,1\}$ in its residue class, and $z_v=(D'_v-A_v)/4$.
- The second identity now fixes every new turn count. Any negative count rejects the candidate. $D'_v=-1$ forces initial black and $D'_v=1$ forces initial white. If $D'_v=0$ then the initial and final colours agree.
- A route must still consume those counts in order without exceeding any of them. An isolated four-step cycle far from the initial pose gives an example of counts that satisfy all the identities but cannot be realized alone.

Conversely, $F=\Delta D$ determines all the face heights modulo four by

$$
H(x,y)\equiv\sum_{i\le x,\ j\le y}(-1)^{x-i+y-j}F(i,j)\pmod 4.
$$

Finite support requires the alternating sum along every row and column to vanish modulo four. These conditions suffice for a finitely supported solution of the congruences since the displayed inverse then vanishes outside the bounding box of $F$. This also recovers the [row and column test](README.md#a-check-on-rows-and-columns).

## A finite bound with prescribed crossings

For a rectangular patch containing neither endpoint and with fixed boundary crossing counts, call the north, east, south and west edge counts at one vertex $n,e,s,w$. Write $a,b,c,d$ for its NE, SE, SW and NW turn counts. The two diagonals represent opposite turn directions, so $\delta=a+c-b-d=\pm D_v$ has magnitude at most one. Substitute $b=e-a$ and $d=n-a$ to get

$$
c=n+e-3a+\delta,\qquad
w=2n+e-4a+\delta,\qquad
s=2e+n-4a+\delta.
$$

The number of visits is $2(n+e)-4a+\delta$. Hence $w\le2n+e+1$, $s\le2e+n+1$ and there are at most $2(n+e)+1$ visits. Sweep the vertices in decreasing order of $x+y$ to propagate upper bounds from the northeast sides. Summing vertex bounds gives a finite, often loose, limit on the path length inside the patch. The other orientations yield additional bounds.

Run `python3 search/check_face_heights.py` from the repository root to check the two unit face cycles and repeated poses in a 600-step all-white run. Two JSON seed files with matching endpoints and explicit `steps` fields may also be passed.
