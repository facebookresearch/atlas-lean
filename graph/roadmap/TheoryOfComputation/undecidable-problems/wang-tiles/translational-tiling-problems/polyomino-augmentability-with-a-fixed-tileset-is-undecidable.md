# Polyomino augmentability with a fixed tileset is undecidable

There is one finite polyomino tileset for which no algorithm decides whether an input planar region is augmentable.

**Theorem (Yang).** There exists a finite set $\mathcal T_0$ of simply connected polyominoes such that it is undecidable, given a finite region $\Gamma\subseteq\mathbb Z^2$, whether $\Gamma$ is [augmentable by $\mathcal T_0$](augmentability-of-a-finite-region-by-polyominoes.md). Only $\Gamma$ varies with the input; $\mathcal T_0$ is fixed outside the input. Consequently its cardinality and the areas of its tiles are constants of this decision problem, but the source gives no numerical bound for either.

## Depends on

- [Augmentability of a finite region by polyominoes](augmentability-of-a-finite-region-by-polyominoes.md)

## Expansion

The source fixes a universal Turing machine $M$ with a one-way-infinite tape. Its finite tileset contains machine tiles emulating $M$, border tiles and filler tiles. The varying finite region $\Gamma_x$ encodes the input word $x$. If $M$ halts on $x$, a finite space-time diagram and the border tiles tile the added part of a rectangle, while filler tiles tile the whole rectangle. Conversely, an augmentation forces a rectangular filler tiling and a border-and-machine tiling of its complement, from which a finite halting computation on $x$ is read.

This page remains not ready because that proof is a section-long construction with prerequisites not represented by pages in the same model. A complete expansion must bridge the source's one-way-infinite-tape Turing-machine halting problem to the graph's machine model, state the machine-tile simulation, and justify the conversion from Wang tiles with boundary colors to ordinary simply connected polyominoes. The manuscript's Appendix A and Appendix B support those details only; they are not used here for additional statement-level claims.

## Sources

- Jed Yang, "Rectangular tileability and complementary tileability are undecidable", *European Journal of Combinatorics* 41 (2014), pp. 20–34, doi:[10.1016/j.ejc.2014.03.008](https://doi.org/10.1016/j.ejc.2014.03.008). Locators use the author manuscript, arXiv:1212.3380v1: Theorem 6.1 and the final sentence of its proof fixing a universal machine, Section 6, p. 10; the construction of $\Gamma_x$ and the two directions of the reduction are on pp. 9–10. Lemma A.1 in Appendix A, pp. 14–15, and Lemma B.1 in Appendix B, p. 16, are proof detail only.
