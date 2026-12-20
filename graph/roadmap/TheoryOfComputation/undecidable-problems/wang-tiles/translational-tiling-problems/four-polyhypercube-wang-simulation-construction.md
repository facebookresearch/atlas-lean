# The four-polyhypercube Wang simulation construction

Given a finite set $W$ of at least three Wang tiles, with $p=|W|\geq 3$, the construction of Yang and Zhang assigns a four-element set $P(W)$ of polyhypercubes in $\mathbb{Z}^4$, called the encoder, selector, linker and filler. Every member of $P(W)$ is a nonempty finite face-connected set of lattice cells, and the construction is effective in the finite tile and color data of $W$.

**Construction.** Regard the fourth coordinate as integer time and divide it into slices of eight frames. Starting from the $8\times8\times8$ cube $K$, its four successive shells $T_1,T_2,T_3,T_4$, and the frame-by-frame matching dent-and-bump blocks $c,C,a,A,b,B,x,X,y,Y,z,Z,E,S$ of Section 3.1, arrange blocks as in Figures 17–19 of the source. The resulting encoder records the tiles and edge colors of $W$, the selector exposes one simulated Wang tile in each well, the linker joins adjacent exposed colors through a time tunnel, and the filler is the block $C$. These are the four members of $P(W)$.

## Depends on

- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)
- [Polycube](../../../../Combinatorics/tilings-board-placements/fixed-polycubes/is-polycube-cells.md)

## Expansion

This construction still needs separate pages for the frame blocks of Section 3.1, the eight-frame lifting convention of Section 3.2, and the four assembled shapes of Section 3.3. Those pages should record the complete finite cell sets represented by the source's layer diagrams, including which half of a slice receives each labeled block, before this definition becomes ready to formalize.

The hypothesis $p\geq 3$ is essential for the construction as stated. The four-dimensional selector lifts the $p$-layer selector of Section 2, while Section 3.4 selects a simulated Wang tile and joins neighboring encoders through windows in the selector's third layer. For $p=1$ or $p=2$, the prescribed selector has no third layer; $p=0$ also leaves the source's layer and color-encoding formulas undefined. The undecidability reduction handles these small inputs by padding before applying the construction.

## Remarks

The source's claims beyond the statement above. It describes this as lifting the particular encoder-selector-linker construction of its Section 2. It does not state a general transformation that takes an arbitrary set of five polycubes in $\mathbb{Z}^3$ to four polyhypercubes in $\mathbb{Z}^4$.

## Sources

- Chao Yang and Zhujun Zhang, "Undecidability of translational tiling of the 4-dimensional space with a set of 4 polyhypercubes", *Science China Mathematics* 68(9), 2025, pp. 2173–2188, doi:[10.1007/s11425-024-2365-2](https://doi.org/10.1007/s11425-024-2365-2); numbering of arXiv:2409.00846v2 ([arXiv](https://arxiv.org/abs/2409.00846v2)): Sections 3.1–3.3, especially the frame definitions on pp. 12–13 and Figures 17–19 with the concluding construction paragraph on pp. 14–15; Section 3.4, pp. 15–16, for selection and color matching through the third layer's windows.
