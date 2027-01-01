# Five-polycube Wang-tile construction

Every finite set of at least three Wang tiles has a computably constructed simulator consisting of exactly five polycubes in $\mathbb Z^3$.

**Lemma.** Let $W$ be a finite [set of Wang tiles](../wang-tiles-and-valid-tilings.md), with $p=|W|\geq 3$. The Yang--Zhang construction produces from $W$ a set

$$
P(W) = \{E_W, S_W, L, F, F^+\}
$$

of five [polycubes](../../../../Combinatorics/tilings-board-placements/fixed-polycubes/is-polycube-cells.md): an encoder $E_W$, a selector $S_W$, a linker $L$, a standard filler $F$, and a bigger filler $F^+$. Each is a nonempty finite face-connected set of cells of $\mathbb Z^3$, and the construction is effective from the finite data of $W$.

If $W$ has $p$ tiles and $q$ edge colors, put $t=\lceil\log_2 q\rceil$. The encoder has $p$ layers of $(2t+2)\times(2t+2)$ functional blocks and stores one Wang tile per layer using binary encodings of its four edge colors. The selector has $p$ layers with outer boundary $(2t+4)\times(2t+4)$ in functional blocks and exposes one encoded tile from the encoder in each vertical well. The linker and the two fillers have fixed shapes, independent of $p$ and $q$.

## Depends on

- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)
- [Polycube](../../../../Combinatorics/tilings-board-placements/fixed-polycubes/is-polycube-cells.md)

## Expansion

The construction still needs pages for the functional blocks and their matching dents and bumps, for the encoder and selector assemblies, and for the connectivity of all five resulting tiles. Its proof is the full construction in Sections 2.1 and 2.2 of the source, not an empty proof-dependency list.

The hypothesis $p\geq 3$ is essential for the construction as stated. Section 2.2 places the vertical matching bump $Z$ and the exposure window on the selector's third layer, and Section 2.3 uses that window to recover a Wang tiling; when $p=1$ or $p=2$, the prescribed $p$ layers contain no third layer. The hypothesis also excludes the degenerate case $p=q=0$, for which the source's formulas for the number of layers and $\lceil\log_2 q\rceil$ are not defined. The empty Wang tile set is immediately non-tileable and can be handled separately in the undecidability reduction.

## Remarks

The source's claims beyond the statement above. Its Acknowledgements reports that the first version had a flaw in the construction of the bigger filler $F^+$; this page follows the corrected construction in arXiv:2409.00846v2.

## Sources

- Chao Yang and Zhujun Zhang, "Undecidability of translational tiling of the 4-dimensional space with a set of 4 polyhypercubes", *Science China Mathematics* 68(9), 2025, pp. 2173--2188, doi:[10.1007/s11425-024-2365-2](https://doi.org/10.1007/s11425-024-2365-2); numbering of arXiv:2409.00846v2 ([arXiv](https://arxiv.org/abs/2409.00846v2)): Section 2.1 and Figures 3--11 (functional blocks and the two fillers), Section 2.2 and Figures 12--14 (the encoder, selector and linker, including the general $p$-tile, $q$-color dimensions and the five-tile summary on pp. 8--9), and the Acknowledgements on p. 17 (the corrected bigger filler).
