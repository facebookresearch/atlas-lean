# Five-polycube Wang simulator tiling equivalence

The five polycubes constructed from a finite Wang tile set with at least three tiles tile all of $\mathbb Z^3$ exactly when that Wang tile set tiles the plane.

**Lemma.** Let $W$ be a finite set of Wang tiles with $|W|\geq 3$, and let $P(W)$ be its [five-polycube simulator](five-polycube-wang-tile-construction.md). Then the following are equivalent:

1. $W$ admits a [valid Wang tiling](../wang-tiles-and-valid-tilings.md) of all of $\mathbb Z^2$.
2. All of $\mathbb Z^3$ admits a [translational tiling](translational-tilings-by-finitely-many-tiles.md) by members of $P(W)$: it is the disjoint union of integer translates of the five polycubes.

Only translations are allowed in the second condition; the polycubes may not be rotated or reflected, and the tiling is exact, with neither gaps nor overlaps.

## Depends on

- [Five-polycube Wang-tile construction](five-polycube-wang-tile-construction.md)
- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)
- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)

## Expansion

The source's proof is a chain of geometric forcing arguments that still needs pages of its own: selectors form aligned two-way infinite wells; encoders fill those wells and independently expose one simulated Wang tile; the two fillers close the lower-level gaps; and linkers close the exposed gaps exactly when adjacent Wang colors match. These arguments also force every simulated horizontal layer to carry the same Wang tiling. Because that whole proof currently has no pages, this lemma remains marked not ready and has no empty `Proof depends on` section.

## Sources

- Chao Yang and Zhujun Zhang, "Undecidability of translational tiling of the 4-dimensional space with a set of 4 polyhypercubes", *Science China Mathematics* 68(9), 2025, pp. 2173--2188, doi:[10.1007/s11425-024-2365-2](https://doi.org/10.1007/s11425-024-2365-2); numbering of arXiv:2409.00846v2 ([arXiv](https://arxiv.org/abs/2409.00846v2)): Section 2.3, proof of Theorem 4, especially the four forcing steps and Figures 15--16 on pp. 9--11 and the equivalence concluded on p. 11.
