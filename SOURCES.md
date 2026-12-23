# Sources, comparisons and attribution

These are the sources used to construct and check this example. The numbers count only initially black cells. The ant itself has no cost. The comparison covers specific publications available to us on 22 December 2026. It does not establish priority.

## Gundersen

Benjamin Gundersen, [*Langton’s ant need not build a highway*](https://hexagonmath.org/pdf/2612.04270v1), Hexagon 2612.04270v1. See the [pinned repository](https://github.com/404RubberDuck/langton-ant/tree/01ecfa1ae4ef170b127efa94d3532e246b116d4d).

The **741-cell** board is the reference. Each lap has four corners connected by repeated blocks. Adding one copy of a 32-turn connector on each side increases the next lap length by 128. Lemma 2 relates all reads at a cell to those at its partner in the previous lap. Theorem 1 proves that no positive period can persist.

- [`sources/gundersen741.txt`](sources/gundersen741.txt) is the [original board](https://github.com/404RubberDuck/langton-ant/blob/01ecfa1ae4ef170b127efa94d3532e246b116d4d/board.txt) with the filename changed. Its 86 rows and 78 columns use $(x,y)=(j-38,46-i)$, starting at $(-8,40)$ facing north.
- [`lean/Challenge.lean`](lean/Challenge.lean) and [`lean/Corner/`](lean/Corner/) supply the [reference formalization](https://github.com/404RubberDuck/langton-ant/tree/01ecfa1ae4ef170b127efa94d3532e246b116d4d/lean). The new finite replay adapts its bit operations and observation lemmas.
- The original board and Lean code carry Gundersen’s [MIT notice](sources/LICENSE-Gundersen.txt). The diagrams in this repository are generated from the boards.

## Morihara

Ryo Morihara, [*Two smaller seeds for the expanding spiral of Langton’s ant*](https://hexagonmath.org/2612.04807v1). See the [source and data](https://github.com/chw5gvkd82-cpu/langtons-ant-spiral-seeds/tree/47ff1c515c4c5efb339c5fdc35b2dc7b91e722b5).

A complete state has a unique predecessor. Leaving colours that the future will never read unspecified gives choices in reverse. Morihara sampled these choices and retained improvements in population or dimensions. The **385-cell** and **487-cell** examples join the reference at its initial pose after 17,542 and 18,487 steps, respectively. The forward check closes the differences under the partner map and tests disjointness from lap zero.

Our bridge adapts the [Lean proof](https://github.com/chw5gvkd82-cpu/langtons-ant-spiral-seeds/tree/47ff1c515c4c5efb339c5fdc35b2dc7b91e722b5/reference/lean) to a later reference lap, arbitrary initial frames and first-read coverage. See [Morihara’s MIT notice](lean/LICENSE-Morihara.txt).

## Kawaguchi and HIVE

Yasushi Kawaguchi and HIVE describe a reduction from 385 through 382 and 239 to [**236**](https://community.wolfram.com/t/langtons-ant-the-expanding-spiral-seed-is-down-to-236-black-squares/28919/1). Three independent exchanges each remove two black cells and add one. Their [**232-cell update**](https://community.wolfram.com/t/langtons-ant-the-expanding-spiral-seed-is-down-to-236-black-squares/28919/2) instead fixes entry and exit conditions in three regions and replaces their interiors. The respective counts fall from 8 to 6, 18 to 17 and 6 to 5. These are the authors’ reported counts. Our starting board comes from Muller.

## Muller

Davi Arthur Muller, [*Langton’s ant spirals*](https://github.com/SyntaxDavi/langtons-ant-spirals/tree/9695aa2a780357680e928ee99c41905997bf317e). The project studies families of corner words and outlines. Its **233-cell** square example was obtained by working backwards from Gundersen’s board.

- [`sources/muller233.txt`](sources/muller233.txt) reproduces [`boards/square_233.txt`](https://github.com/SyntaxDavi/langtons-ant-spirals/blob/9695aa2a780357680e928ee99c41905997bf317e/boards/square_233.txt) byte for byte. Muller licenses the board under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), as stated in the [upstream license section](https://github.com/SyntaxDavi/langtons-ant-spirals/blob/9695aa2a780357680e928ee99c41905997bf317e/README.md#licence).
- **Changes made here.** We translated row and column indices to $(j-29,36-i)$, checked the original 233 cells against lap 3 at step 26,458, and changed the initial colours in [290 recorded edits](search/history.jsonl). Relative to the original, 103 black cells remain, 130 were removed and 70 were added. The resulting board appears in the JSON, grid, Lean input, figures and note. The log also describes intermediate adaptations. The original attribution applies throughout.
- The proof of the 173-cell board uses Gundersen’s theorem directly. It does not require the claims about other spiral families.
- The [square](records/README.md) and [rectangular](rectangles/README.md) research seeds continue the adaptation of Muller’s board. Each folder includes a change log from its named parent. The license and attribution for the source board also apply to those data, the generated proof inputs and the diagrams.

The two-axis construction reuses the same three blocks as Gundersen. It varies the connector counts on opposite pairs of sides. Muller's family varies the corner words. The proofs and checks here are independent of the results reported about those families.

## Ellwood

Maren Ellwood (pen name), [*A 231-Cell Seed for the Expanding Spiral of Langton’s Ant*](https://github.com/hggy6frdch-hue/langton-ant-231/blob/df0b2d8eb89ae5e6c942a29d45ee706481e33e2a/paper.md). The **231-cell** example uses deletions, exchanges, compensating additions and equal-cost moves from a Morihara seed. It joins the reference after 21,310 steps. The linked note states the reference theorem and the visit-list identity as premises. The example serves as a comparison here.

## Lower bounds

[Hao Ke's one-cell analysis](https://github.com/kehao95/langtons-ant-core/tree/3e9fa6229cc5667e2869887d21e07c6ea55697a5/one_black) and the two-cell project linked below motivated our [independent one-cell check](bounds/one/README.md). The new checker and hints are generated from the ant rule. Our Lean lemmas cover the insertion of repeated blocks and the consistency of finite prefixes. The trajectory tests are separate.
The [two-cell Lean project](https://github.com/imfinn/langton-two-black/tree/55d4e6d3c6ecb99f4271d34cc05aea12e2f1e8ae) treats unbounded placements. A separate [computer-assisted analysis of three initial cells](https://github.com/Mutsu-Saki-841/Langton-Highway/tree/0912c96467d1c3bc94b8e6fadd888d92b23f0edd/volume-ii/paper) reports eventual highways for all such placements. Taken together these reports would put the minimum at least at 4. We did not independently rebuild those projects. Neither is needed for the 173-cell upper bound.

The lower bound in our [Lean proof](lean/SmallSeed/Verified.lean) concerns a prescribed 19,734-turn prefix. It gives no universal restriction on the turn word of another seed.
