# A two-donor reduction from 146 to 145 marks

The example starts with `w146.in`, a 146-cell board at $(21,1)$ facing north. Two other successful boards use 146 and 147 marks. Their changes relative to this baseline carry the same three-site adjustment. Applying both changes by symmetric difference cancels that adjustment and saves one mark.

## Rebuild all three boards

From this directory run

```sh
ref=../../sources/gundersen741.txt
d=$(mktemp -d)
python3 -B combine.py "$ref" "$d"
```

The script uses the Python standard library. It reads `w146.in` and `masks.json`, writes both donors as `northwest` and `northeast`, and finds the improved board `northwest_northeast_xor`. Each board is saved as JSON and as a text file with extension `.in`. The run also produces `report.json`. The improved text file has SHA-256 `b5b82addc36452844b5c4796eada34e696089f247173efae3d91b18770699050`.

| Board | Initial marks | Comparison time | All initial marks read by step |
| --- | ---: | ---: | ---: |
| Baseline | 146 | 22,534 | 16,534 |
| Northwest donor | 146 | 23,038 | 17,030 |
| Northeast donor | 147 | 22,590 | 16,590 |
| Combined | **145** | 24,218 | 18,210 |

## Why this pair was worth testing

For a baseline dark set $B$, write $A$ and $C$ for the two masks of cells to toggle. Each edited cell contributes $-1$ if it was black in $B$ and $+1$ otherwise. Denote the sum over a mask by $w$. The overlap is

$$A\cap C=\{(3,19),(7,17),(9,16)\}.$$

The first two cells are white on the baseline, the third black. Thus $w(A\cap C)=1$. The northwest mask has cost zero, the northeast mask has cost one. Consequently

$$w(A\triangle C)=w(A)+w(C)-2w(A\cap C)=0+1-2=-1.$$

The resulting mask removes eight black cells and adds seven. This identity is useful as a fast filter over many donor pairs. A pair of non-improving masks can only give a cheaper symmetric difference if they overlap with positive total cost.

The cost alone gives no guarantee about the walk. The script tests every cheaper candidate among the symmetric difference, union, intersection and both set differences. The northwest-only difference also costs one fewer mark. It fails to join within the tested time range. The combined mask joins successfully. The default comparison limit is the baseline time plus 4,500 steps. That limit is a search parameter, with no assertion about later behavior for failed candidates.

## Finite verification

All four boards use the rectangular reference index $(1,0)$. Use the coordinate partner $f(t)=t+2$ for negative $t$, and $f(t)=t-2$ otherwise. The target pose is $(-10,40)$ facing north. The target color at $(x,y)$ is the original reference color at $(f(x),y)$.

At a matching pose the script takes the symmetric difference with the target, projects by $(x,y)\mapsto(f(x),y)$ and closes forward under $(u,v)\mapsto(f(u),f(v))$. The reference's first 2,488 steps determine the forbidden footprint. For the combined board the raw difference has 1,436 sites, the projection has 1,384 sites and its closure has 2,077 sites. The closure has empty intersection with that footprint. The conclusion about the infinite walk uses the rectangular reference theorem.
