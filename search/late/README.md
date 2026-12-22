# How much freedom does a later comparison give?

Let $F_i$ be the set of cells read on reference square lap $i$, starting with the 741-cell board on lap zero. Let $U_i=\bigcup_{j\ge i}F_j$. A successful comparison at lap $i$ checks the prescribed pose and the colors on $U_i$. The reference's lap length is $2488+128i$.

Moving the comparison from lap zero to lap $r$ releases exactly

$$
\boxed{|U_0\setminus U_r|=16r^2+488r}
$$

terminal color constraints. They also index all possible last disagreements with the reference segment leading to that later comparison. The count is a number of cells, with multiple visits counted once.

| Later lap $r$ | Appended steps $L_r$ | Released sites |
| ---: | ---: | ---: |
| 1 | 2,488 | 504 |
| 2 | 5,104 | 1,040 |
| 3 | 7,848 | 1,608 |
| 4 | 10,720 | 2,208 |

## Counting proof

Use Gundersen's footprint identity $F_i=P^{-i}(F_0)$, where $P(x,y)=(f(x),f(y))$ and $f(t)$ adds two to negative integers and subtracts two from others. Here inverse powers mean set preimages.

Define $Q_i=F_i\setminus U_{i+1}$. This is the set of sites whose **last** reference read is on lap $i$. Preimages commute with set difference and arbitrary unions, so $Q_i=P^{-i}(Q_0)$. These sets are pairwise disjoint and their first $r$ layers partition $U_0\setminus U_r$.

Put $C=\{-2,-1,0,1\}$. An integer outside $C$ has a unique preimage under $f$, also outside $C$. An integer in $C$ has two preimages, exactly one of them in $C$. It therefore has $i+1$ preimages after $i$ steps. No point in $C^2$ belongs to $Q_0$ because $P^2$ fixes every such point.

A finite computation from the 741-cell input gives $|F_0|=1277$. Among the cells in $Q_0$, 472 have no coordinate in $C$, and 32 have one coordinate in $C$. The check of future membership is finite since each $P$-orbit eventually enters $C^2$. Thus

$$
|Q_i|=472+32(i+1)=504+32i.
$$

Summing over $0\le i<r$ proves the formula.

## Last-disagreement lemma

Suppose a walk succeeds at lap $r$ after $T\ge L_r=64r^2+2424r$ steps. Compare its final $L_r$ turn bits with the reference turns from lap zero up to lap $r$.

If the words coincide, reversing the moves from the common end pose gives the same earlier pose. Every site read during the common segment had the same color at its first read, hence at the start of the segment. All other sites in $U_0$ belong to $U_r$ and agree by the final comparison. Thus the original walk already passes at time $T-L_r$ against lap zero. Conversely such an earlier match forces the same word by induction on the steps.

Otherwise take the last unequal turn. Reversing the identical subsequent turns determines the same outgoing pose for that step in both walks. They departed the same cell $q$ along the same edge, with **opposite incoming headings** because the turns differed. Their post-turn colors at $q$ are opposite. A later read of $q$ in the common segment would force another unequal turn. Hence this step is the reference's last read of $q$ in the segment. The opposite colors persist to the end, so $q\notin U_r$. Consequently $q\in U_0\setminus U_r$.

For each released site the last reference read determines a single turn index and a single reversed incoming pose. Every such alternative is attainable if the earlier pose and initial colors are unrestricted. At the later match toggle only that site's color, then reverse the reference duration. The ant dynamics are bijective. The outgoing heading gives the previous position and the current color there determines the previous turn after undoing the flip. The reverse paths therefore agree up to the selected last visit and diverge there.

This describes the possible locations of the last differing turn. It places no bound on the number of different earlier walks or on the minimum initial population.

## Finite checks and a near-record example

Run from the repository root. The first check reproduces the core counts, tests all 504 single-site terminal toggles up to their last disagreements and checks the predicted layers by direct simulation for the first eight laps. The general conclusion uses the footprint identity. The second check adds a concrete example.

```sh
d=$(mktemp -d)
python3 search/late/check.py sources/gundersen741.txt
python3 records/check.py --export "$d"
python3 search/late/check.py sources/gundersen741.txt --seed "$d/143.in"
```

Adding the mark $(-31,-26)$ to the square 143-cell board gives a 144-cell board passing at lap one at step 23,914. At the corresponding earlier time, step 21,426, it is at $(-6,38)$ instead of $(-8,40)$. The last differing turn in the aligned length-2,488 segment occurs at zero-based index 936 at $(-30,-26)$. The new walk arrives facing north and the reference arrives facing south. This is an example of the extra freedom, with one additional initial mark.
