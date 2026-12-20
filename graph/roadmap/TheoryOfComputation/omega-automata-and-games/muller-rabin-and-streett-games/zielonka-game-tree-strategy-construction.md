# Strategy construction on a Zielonka game tree

The game tree of Dziembowski, Jurdziński and Walukiewicz refines the Zielonka tree of a Muller objective by attaching subarenas to its nodes. Its purpose is to construct a strategy on Eve's winning region, not to change the objective of the game.

## Expansion

- Describe the subarenas associated with the color labels (Definition 4). In an infinite subarena the attractor may require ordinal stages, with unions at limits. The move at an anchor uses a positional strategy that forces a visit to the target from the entire transfinite attractor (remark after Definition 3; Definition 9).
- Give the numbering of leaves: at an Eve node the child subtrees use successive blocks of numbers; at an Adam node the numbering of each child starts at the same number (Definition 5 and the numbering following Theorem 6).
- Give the anchor selected by the current vertex and memory state, and the update and move at that anchor (Definitions 7–10). Account for the memory bound and for why every play consistent with the resulting strategy is winning (Lemma 11).

## Depends on

- [Arenas, strategies and memory structures](arenas-strategies-and-memory-structures.md)
- [Muller, Rabin and Streett objectives](muller-rabin-and-streett-objectives.md)
- [Zielonka tree of a Muller condition](zielonka-tree-of-a-muller-condition.md)
- [Attractor](../parity-games/attractor.md)

## Proof depends on

- [A positional strategy reaches the target from its transfinite attractor](transfinite-attractor-positional-strategy.md)

## Sources

- S. Dziembowski, M. Jurdziński and I. Walukiewicz, [“How much memory is needed to win infinite games?”](https://crypto.ethz.ch/publications/files/DzJuWa97.pdf), *LICS* (1997), §3, Definitions 3–5, the remark after Definition 3, Theorem 6, Definitions 7–10 and Lemma 11.
- N. Fijalkow, “Introduction”, in N. Fijalkow (ed.), *Games on Graphs: From Logic and Automata to Algorithms*, Cambridge University Press (2026), [§1.2, Remark 1.3](https://arxiv.org/pdf/2305.10546v2#page=20) (ordinal stages in arbitrary arenas).
