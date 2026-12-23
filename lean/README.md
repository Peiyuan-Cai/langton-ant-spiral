# A Lean 4 proof for 173 black cells

The entry point is [SmallSeed.lean](SmallSeed.lean). The theorem `SmallSeed.counterexample` exhibits a finite set of cardinality 173 for the infinite-lattice model in [Challenge.lean](Challenge.lean). It rules out every positive eventual period of the turn sequence and the specific 104-letter highway in that model.

## Rebuild

Use Lean 4.19.0, selected by `lean-toolchain`, with the dependencies pinned in `lake-manifest.json`. Run from this directory. A first build downloads dependencies.

```sh
lake build
```

Lake can check the four replay modules in parallel. Lower `LEAN_NUM_THREADS` if necessary to reduce peak memory. All project modules use `--trust=0` and `-DautoImplicit=false`. A fresh build can take several minutes. The optional Mathlib cache speeds up the dependencies.

To check every generated source against the published JSON, run the following command. This cross-check is separate from the proof. Lean needs no Python to build the checked-in files.

```sh
python3 make_input.py ../seed.json --check
```

Running the generator without `--check` rewrites the input, checkpoints and theorems for a new candidate. Review any changes before rebuilding.

## Optional audit after the build

[GridAudit.lean](GridAudit.lean) independently checks the text grid and proves the theorem for that file. [Inventory.lean](Inventory.lean) checks the logical dependencies and [KernelAudit.lean](KernelAudit.lean) replays the proof terms in a fresh kernel environment. See the [commands and expected results](../VERIFICATION.md#checks-after-compilation).

## Research seeds

Build the [116-cell proof](EastSeed.lean) with `lake build EastSeed`.
[EastGrid](EastGrid.lean) proves the statement directly for the published
text grid. The [verification guide](../rectangles/east/README.md#verification)
includes commands for both checks and the kernel replay.

The earlier [133-cell square](RecordSeed.lean) uses `lake build RecordSeed`.
The [research log](../records/README.md) covers earlier square starts.
The default `lake build` still proves the 173-cell result.

## An optional target for bounds

[Suffix.lean](Suffix.lean) proves a bound for an arbitrary initial board that eventually follows the reference turn sequence. It also certifies the matching examples. Rebuild it with `lake build Suffix`. The [proof guide and audit commands](../bounds/SHARP.md) give the quantifiers and explain why a long startup can evade the lower bound for an immediate join.

## What the theorems say

| Name in `SmallSeed` | Statement |
|---|---|
| `cardinality` | The set after normalization and deduplication has 173 elements. |
| `initial_color` | The ant starts on white. |
| `synchronized` | At all offsets after 26,154 moves, the ant has the turns and poses of the reference after 7,848 moves, up to the stated coordinate change. |
| `nonperiodic` | For every $T$ and $P>0$, two turns $P$ steps apart disagree at some $t\ge T$. |
| `not_highway` | No starting time and phase match the fixed 104-letter word forever. |
| `counterexample` | A single existence statement gives the count, nonperiodicity and exclusion of the highway. |
| `prefix_bound` | A board reproducing exactly the first 19,734 turns of this example requires at least 173 initial black cells. |

The last claim applies only to that prescribed prefix. It leaves open the possibility of a smaller counterexample with different turns. The theorem [`Checks.prefix_subset`](SmallSeed/Prefix.lean) gives the underlying inclusion of sets.

## Proof structure

1. [`Challenge.lean`](Challenge.lean) starts each run at the origin facing north. The JSON uses the paper coordinates with the ant at $(25,7)$ facing north. [`Start.frame`](SmallSeed/Bridge.lean) sends the starting pose to the paper origin $(-8,40)$ facing north. [`Corner.physical`](Corner/Walk.lean) then adds $(8,-40)$ to the point. Together these transformations subtract $(25,7)$ for the candidate. The reference subtracts its own initial position $(-8,40)$.
2. [`Buffer.lean`](SmallSeed/Buffer.lean) represents a finite board by bits on $[-64,64]^2$ and proves the corresponding statements about the whole lattice. A read outside that window fails the finite computation. There is no wrapping or wall.
3. [`Input.lean`](SmallSeed/Input.lean) gives the list of coordinates and proposed checkpoints. `ReplayA` through `ReplayD` check the candidate and reference segments with `decide +kernel`. Each segment records its exact input and output pose, board mask and pending initial cells. [`Verified.lean`](SmallSeed/Verified.lean) composes the checked segments.
4. [`Bridge.lean`](SmallSeed/Bridge.lean) proves the implication from the finite certificate to permanent agreement, using the reference proof in [`Corner/Main.lean`](Corner/Main.lean). For entry at lap $k$ it is enough to cover the differences by a set $\Delta$ and verify a finite guard $G$ such that

$$
f^k(\Delta)\subseteq G,\qquad f(G)\subseteq G,\qquad G\cap F_0=\varnothing.
$$

Here $F_0$ contains all sites read in lap zero and $f$ is Gundersen's partner map. The infinite tail is handled entirely on the unbounded lattice. The sizes of the intermediate sets in the paper are computed by Python. Lean checks the inclusions, disjointness and theorems above without relying on those auxiliary counts.

The final files use `#print axioms` for auditing. The kernel checks the finite computations. The project does not introduce an axiom for the original spiral theorem.

## Sources

- Benjamin Gundersen, [*Langton’s ant need not build a highway*](https://hexagonmath.org/pdf/2612.04270v1). The [pinned Lean project](https://github.com/404RubberDuck/langton-ant/tree/01ecfa1ae4ef170b127efa94d3532e246b116d4d/lean) supplies `Challenge.lean` and the imported `Corner` modules. The buffer proofs adapt its bit and observation lemmas. [MIT notice](LICENSE-Gundersen.txt).
- Ryo Morihara, [pinned Lean sources](https://github.com/chw5gvkd82-cpu/langtons-ant-spiral-seeds/tree/47ff1c515c4c5efb339c5fdc35b2dc7b91e722b5/reference/lean). The closure and coupling argument adapts `Spiral385x17542`. This version handles a later lap, a change of starting frame and first-read coverage. [MIT notice](LICENSE-Morihara.txt).
- The 173-cell input is an adaptation of [Davi Arthur Muller’s 233-cell board](../SOURCES.md). See the credit and changes there.

## Research branch

`lake build` continues to build the 173-cell release. The additional
libraries below may be built individually. Follow the linked notes
for grid checks, post-build verification and the scope of each result.

| Target | Result |
|---|---|
| `RecordSeed` | [Smaller input reaching the reference spiral](../records/README.md) |
| `Suffix` | [Sharp cost for a reference turn suffix](../bounds/SHARP.md) |
| `EastSeed` | [A 116-cell start for the one-unit wide spiral](../rectangles/east/README.md) |
| `FlatSeed` | [A 126-cell start for the two-unit wide spiral](../rectangles/flat/README.md) |
| `DeepSeed` | [A 127-cell start for the one-unit wide spiral](../rectangles/deep/README.md) |
| `SlimSeed` | [A 134-cell start after two contractions](../rectangles/slim/README.md) |
| `NarrowSeed` | [A 137-cell start for the tall spiral](../rectangles/narrow/README.md) |
| `RectResults` | [Independent axis lengths, turn sequences and two rectangular examples](../RECTANGULAR.md) |
| `RectXYOptimal`, `RectXYStartup` | [Exact demand by phase and sharp cost after any delay](../bounds/RECT_OPTIMAL.md) |
| `RectXYFrontier` | [Obstruction to empty connectors](../bounds/FRONTIER.md) |
| `RectXYPeriod`, `RectXYSigned` | [Nine base cases and the signed extension](../bounds/PERIOD.md) |
| `RectXYEdge` | [Sharp costs, minimizing offsets and suffix classes for every signed pair](../bounds/EDGE_LEAN.md) |
| `RectXYDistinct.Equivalence` | [When two verified trajectories have a common infinite suffix](../bounds/EDGE_LEAN.md#suffix-classes-and-their-exact-costs) |
| `Isolation` | [A population bound using isolated black cells](../bounds/isolation/README.md) |

The additional commands to replay local declarations use the same
[verification procedure](../VERIFICATION.md#checks-after-compilation).
Run them with the corresponding target name.
