# Correctness of the four-polyhypercube Wang simulation

Let $W$ be a finite set of Wang tiles with $|W|\geq 3$, and let $P(W)$ be its [four-polyhypercube simulation set](four-polyhypercube-wang-simulation-construction.md). Then $W$ admits a valid tiling of $\mathbb{Z}^2$ if and only if $P(W)$ tiles all of $\mathbb{Z}^4$ exactly by integer translations. On the right, copies may be translated but not rotated or reflected, cover every lattice cell, and do not overlap.

## Depends on

- [The four-polyhypercube Wang simulation construction](four-polyhypercube-wang-simulation-construction.md)
- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)
- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)

## Expansion

The proof in Section 3.4 of the source is a section-long rigidity argument. For Wang tile sets with at least three tiles, it uses the five-polycube Wang simulator tiling equivalence from Section 2.3 as its bridge to the three-dimensional construction; that companion result belongs on the three-dimensional expansion rather than being restated here. An Atlas page for the bridge is being added by a sibling expansion and should become a formal proof dependency once that page exists. The remaining four-dimensional argument still needs pages for its intermediate results:

- every tiling by $P(W)$ contains selectors, and their matching blocks force an eight-frame slice lattice of two-way infinite wells;
- the $S$ blocks synchronize the selector pattern and the $E$ blocks synchronize the encoder pattern between adjacent slices;
- the encoder in each well selects one simulated Wang tile; and
- fillers close the isolated gaps, while linkers tile each two-way infinite time tunnel exactly when the adjacent simulated Wang edges have the same color.

Together these results recover a valid $W$-tiling from any $P(W)$-tiling and extend any valid $W$-tiling through all time slices to a $P(W)$-tiling.

## Sources

- Chao Yang and Zhujun Zhang, "Undecidability of translational tiling of the 4-dimensional space with a set of 4 polyhypercubes", *Science China Mathematics* 68(9), 2025, pp. 2173–2188, doi:[10.1007/s11425-024-2365-2](https://doi.org/10.1007/s11425-024-2365-2); numbering of arXiv:2409.00846v2 ([arXiv](https://arxiv.org/abs/2409.00846v2)): Section 2.3, p. 11 (the five-polycube Wang simulator tiling equivalence for sets of at least three Wang tiles, used as the bridge), and Section 3.4, pp. 15–16 (the opening construction of $P$, the six rigidity bullets, and the concluding tiling equivalence after Figure 20).
