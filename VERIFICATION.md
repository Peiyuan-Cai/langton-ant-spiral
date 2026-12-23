# Verification record for the 173-cell board

For the 116-cell research result see the [verification commands](rectangles/east/README.md#verification) and [transcript](rectangles/east/verification.txt). For earlier results see the [square](records/README.md#reproduce-the-checks) and [rectangular](rectangles/README.md#check-the-boards) verification records.

Checked on 22 December 2026 on x86-64 Linux. The results below distinguish the mathematical proof, checks on the published files and the optional search. They apply to the files in [CHECKSUMS.sha256](CHECKSUMS.sha256).

## Lean 4

Lean 4.19.0 (commit `6caaee842e94`), Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The dependency revisions are in [lake-manifest.json](lean/lake-manifest.json).

```sh
cd lean
lake build
lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 SmallSeed.lean
```

The build passed, including a rebuild in a separate directory with only the pinned dependencies reused. The project modules were built from source. The finite steps use `decide +kernel`. The main theorem quantifies over arbitrary natural starting times and positive periods, on the infinite lattice of the [original challenge](lean/Challenge.lean).

| Declaration in `SmallSeed` | Axioms reported by Lean |
|---|---|
| `verified` | `propext` |
| `initial_color`, `cardinality` | `propext`, `Classical.choice`, `Quot.sound` |
| `synchronized`, `nonperiodic`, `not_highway` | `propext`, `Classical.choice`, `Quot.sound` |
| `counterexample`, `prefix_bound` | `propext`, `Classical.choice`, `Quot.sound` |

The project uses no `sorry`, `admit`, `native_decide` or added axioms. The prefix bound is conditional on reproducing the first 19,734 turns. The nonperiodicity theorem has no assumption about a future trajectory.

## Checks after compilation

From the `lean` directory, run these three additional checks after `lake build`. Each is independent of the Python generator. Use an absolute path for the first command so Lean can locate the parent directory of the text grid.

```sh
lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 "$PWD/GridAudit.lean"
lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 --run Inventory.lean
lake env lean -j1 -s262144 -DautoImplicit=false --trust=0 --run KernelAudit.lean
```

1. [GridAudit.lean](lean/GridAudit.lean) reads [board.txt](board.txt) directly. Lean checks the header, all 67 rows and the alphabet. Each black square in row $i$ and column $j$ becomes $(j-54,29-i)$ in the frame with the ant at the origin. `GridAudit.board_eq` identifies this set with the one used by the proof. `GridAudit.statement` proves the population, white starting square, nonperiodicity and highway exclusion for the text file itself. In a separate negative test, moving one mark a single cell while keeping the count at 173 caused the equality check to fail.
2. [Inventory.lean](lean/Inventory.lean) reads the compiled declarations in the 32 local modules imported through `SmallSeed`. The build contained 993 logical declarations, including 704 theorems. Lean also generated 1,168 unsafe or partial declarations for computation. No theorem was skipped, no logical declaration relied on any skipped entry, and no local logical axiom was present.
3. [KernelAudit.lean](lean/KernelAudit.lean) creates a fresh environment with only the four direct Mathlib imports and their dependencies. For each project module in dependency order, it sends the logical declarations from the compiled modules to `Lean.Environment.replay`, compares their types and checks for the final theorems. This takes several minutes. It uses Lean’s own kernel a second time. Mathlib dependencies and the Lean implementation remain trusted.

## Finite checks

Run from the repository root.

```sh
sha256sum -c CHECKSUMS.sha256
python3 verify.py
python3 -m unittest discover -s tests -v
python3 lean/make_input.py seed.json --check
python3 search/replay.py --windows
```

| Quantity | Expected |
|---|---|
| Initial population and pose | 173, $(25,7)$ north on white |
| Updates and distinct sites read before comparison | 26,154 and 5,953 |
| Right and left turns | 14,207 and 11,947 |
| Last first read of an initial black cell | Update 19,733 at $(30,-1)$, counting from zero |
| Comparison pose in paper coordinates | $(-14,46)$ north |
| Reference updates | 7,848, start of lap 3 |
| Candidate black, reference black, common black | 2,433, 1,137, 1,109 |
| Differing sites, their image after three partner steps | 1,352 and 1,057 |
| Closed set, first-lap footprint, intersection | 1,701, 1,277, 0 |
| Verified intermediate and endpoint boards | 291 |

The `sha256` field printed by `verify.py` identifies the mathematical input in paper coordinates. Its value is `cafa88fc10afcc569a8cf367988bcc17a72d9476b0dc5071935f6ab9dfa52027`. It hashes a compact JSON object with sorted keys `black`, `dir` and `pos`, lexicographically sorted coordinates, direction `"N"` and no trailing newline. File hashes in the manifest include whitespace and the extra certificate fields.

The tests use a second simulator with complex directions. They read the coordinate list, reference grid, checkpoint masks and guard directly out of the Lean files. They also try removing the last initial black cell read, changing the comparison time and adding a distant mark at $(-48,80)$. The extra mark leaves the comparison pose intact but is read by a later lap. The closure check rejects it.

### Earliest turn agreement

The proof compares at a convenient lap boundary. The actual common turn suffix begins **2,705 steps earlier**, at candidate time 23,449 and reference time 5,143. The finite traces agree from there through the comparison, and disagree on the preceding turn. A different time offset would make the reference tail eventually periodic by comparison of the two alignments. This refinement uses the finite trace and the nonperiodicity theorem. It is separate from the formal theorem `synchronized`.

## Search and figures

The complete edit log reproduces the final board without running the search. The [C++ rerun](search/README.md#rerun-the-final-search) also reproduced the final 93 edits and the board with GCC 14.2.0. Those checks give provenance. The Lean proof is independent of them.

```sh
python3 figures/render.py
python3 paper/build.py
```

The figures use only the Python standard library. Building the four-page note also needs Inkscape 1.x and a pdfLaTeX installation with the packages listed in [note.tex](paper/note.tex). The build generates the table on page 4 from the JSON. The 173 coordinates were read back from the finished PDF and compared with that input. PDF metadata may differ between builds.
