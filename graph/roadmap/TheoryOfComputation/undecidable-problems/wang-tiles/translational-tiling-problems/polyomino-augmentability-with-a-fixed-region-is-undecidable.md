# Polyomino augmentability with a fixed region is undecidable

There is one finite simply connected planar region for which no algorithm decides augmentability when the polyomino tileset is the input.

**Theorem (Yang).** There exists a finite simply connected region $\Gamma_0\subseteq\mathbb Z^2$ such that it is undecidable, given a finite set $\mathcal T$ of simply connected polyominoes, whether $\Gamma_0$ is [augmentable by $\mathcal T$](augmentability-of-a-finite-region-by-polyominoes.md). Only $\mathcal T$ varies with the input; $\Gamma_0$ is fixed outside the input. The source gives no numerical bound for the area of $\Gamma_0$, the number of input polyominoes or their areas.

## Depends on

- [Augmentability of a finite region by polyominoes](augmentability-of-a-finite-region-by-polyominoes.md)

## Expansion

At the end of Section 6, the source sketches a role exchange in its halting reduction. The input-dependent region $\Gamma_x$ is added as one tile, while the fixed upper-left filler tile $TL'$ is removed from the tileset and its polyomino region becomes $\Gamma_0$. A halting computation then exchanges the two tilings used in the original augmentation: the filler tiling with $TL'$ removed tiles the added part, and the border-and-machine tiling with $\Gamma_x$ filled by its new tile tiles the enlarged region.

This page remains not ready because the proof is not represented by graph pages. A complete expansion must bridge undecidability for the source's one-way-infinite-tape Turing machines to the graph's machine model, state the machine-tile simulation, and justify the geometric conversion to ordinary simply connected polyominoes. It must also spell out that, after $TL'$ is removed, the remaining encoded polyominoes cannot tile the fixed region by themselves; the source's final one-sentence sketch does not separately check that point under the non-strict definition of augmentability. The appendix constructions are retained here only as proof detail, not as statement-level claims.

## Sources

- Jed Yang, "Rectangular tileability and complementary tileability are undecidable", *European Journal of Combinatorics* 41 (2014), pp. 20–34, doi:[10.1016/j.ejc.2014.03.008](https://doi.org/10.1016/j.ejc.2014.03.008). Locators use the author manuscript, arXiv:1212.3380v1: Theorem 6.1 and the fixed-region role exchange in the penultimate sentence of its proof, Section 6, p. 10; the construction being exchanged occupies pp. 9–10. Lemma A.1 in Appendix A, pp. 14–15, and Lemma B.1 in Appendix B, p. 16, are proof detail only.
