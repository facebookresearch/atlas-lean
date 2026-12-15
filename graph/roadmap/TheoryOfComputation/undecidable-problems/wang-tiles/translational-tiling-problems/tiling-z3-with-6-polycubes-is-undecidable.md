# Translational tiling of three-dimensional space with six polycubes is undecidable

No algorithm decides, given a set of six polycubes, whether translated copies of them tile three-dimensional space.

A tile is a finite subset of $\mathbb{Z}^n$, identified with the union of its closed unit cubes; a *polycube* is a nonempty finite face-connected tile in $\mathbb{Z}^3$. A set of tiles *tiles* $\mathbb{Z}^n$ when $\mathbb{Z}^n$ is the disjoint union of translates of the tiles, as for [translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md); rotations and reflections are not allowed.

**Theorem.** Translational tiling of three-dimensional space with a set of six polycubes is undecidable.

The number of tiles is fixed at six and their shapes are the input, and the tiles are connected. The source asks whether five tiles suffice in dimension $3$ or $4$.

## Depends on

- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)
- [Polycube](../../../../Combinatorics/tilings-board-placements/fixed-polycubes/is-polycube-cells.md)
- [Decidability by multi-stack machines](../../../models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The tiling problem is undecidable](../the-tiling-problem-is-undecidable.md)

## Remarks

The source's claims beyond the statement above. "As a consequence of Theorem 4, translational tiling of $\mathbb{Z}^n$ ($n \ge 4$) with a set of $6$ tiles is undecidable." (arXiv:2408.02196v1, Remark 2; its tiles are arbitrary finite subsets of $\mathbb{Z}^n$, not polycubes). The quotation is from that preprint, and whether the published version keeps this remark was not checked.

## Expansion

The proof reduces Wang's domino problem, following Ollinger's framework for tiling with a fixed number of tiles and the authors' earlier polyomino constructions. From a set $W$ of Wang tiles, Sections 2 and 3 build six polycubes out of $8 \times 8 \times 8$ functional cubes and half cubes carrying bumps and dents: a *meat* that encodes all the tiles of $W$ at once, with the colors encoded by half cubes above and below its main part, and a jaw, a filler, a tooth and two links that force the copies of the meat into an arrangement where adjacent colors match; the third dimension removes the need for rotated copies. Section 3 then shows that the six polycubes tile $\mathbb{Z}^3$ if and only if $W$ tiles the plane. A good expansion gives the construction — the meat, jaw, filler, tooth and two links of Section 3, Figures 10 to 16 — a page, and the equivalence a page.

## Sources

- C. Yang and Z. Zhang, "Undecidability of translational tiling of the 3-dimensional space with a set of 6 polycubes", *Proceedings of the American Mathematical Society* 153(8):3541–3554, 2025, doi:[10.1090/proc/17186](https://doi.org/10.1090/proc/17186); read in arXiv:2408.02196v1 ([arXiv](https://arxiv.org/abs/2408.02196v1)), whose numbering is used and whose published numbering and text were not checked: Theorem 4, stated in Section 1 and proved in Sections 2 and 3, and the open questions of Section 4.
