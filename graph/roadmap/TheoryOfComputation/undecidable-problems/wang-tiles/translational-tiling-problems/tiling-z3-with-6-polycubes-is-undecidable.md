# Translational tiling of three-dimensional space with six polycubes is undecidable

No algorithm decides, given a set of six polycubes, whether translated copies of them tile three-dimensional space.

A tile is a finite subset of $\mathbb{Z}^n$, identified with the union of its closed unit cubes; a *polycube* is a nonempty finite face-connected tile in $\mathbb{Z}^3$. A set of tiles *tiles* $\mathbb{Z}^n$ when $\mathbb{Z}^n$ is the disjoint union of translates of the tiles, as for [translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md); rotations and reflections are not allowed.

**Theorem.** Translational tiling of three-dimensional space with a set of six polycubes is undecidable.

The number of tiles is fixed at six and their shapes are the input, and the tiles are connected. The source asks whether five tiles suffice in dimension $3$ or $4$.

## Depends on

- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)
- [Polycube](../../../../Combinatorics/tilings-board-placements/fixed-polycubes/is-polycube-cells.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The tiling problem is undecidable](../the-tiling-problem-is-undecidable.md)

## Remarks

The source's claims beyond the statement above. Remark 2 of arXiv:2408.02196v1 derives from Theorem 4 that translational tiling of $\mathbb{Z}^n$ ($n \ge 4$) with a set of $6$ tiles is undecidable; its tiles are arbitrary finite subsets of $\mathbb{Z}^n$, not polycubes. The remark is cited from that preprint, and whether the published version keeps it was not checked.

## Expansion

The reduction follows Ollinger's framework and the authors' earlier polyomino constructions. The empty Wang system cannot tile the plane; reject it before the construction. The functional-cube bisection and complementary color-block pages describe the basic cell sets relative to a prescribed dent. The exact profiles of the color pair, the other three half-cube pairs, and the three vertical connectors still require specification from Section 2, Figures 5–9.

The construction in Section 3.1, Figures 10–14, requires all six shapes for an arbitrary nonempty finite Wang tile set $W$: one meat with one segment per Wang tile and binary color words encoded by lower and upper half-cube attachments; the two-mouthed jaw, each mouth gripping at most all but one segment; the filler for unoccupied mouth positions; the tooth made from the bumped color block; and the two fixed-orientation links, whose spans are determined by the jaw. The construction must specify the interfaces of both oriented links with the actual color-block profiles.

For Section 3.2, the proof still needs to force the use of meat and derive the horizontal pattern with one exposed Wang tile per meat from the placements of jaws and fillers (Figure 15). The vertical stacking lemma treats blocks confined to a common connector column; the global argument must show that every tiling has these aligned connector columns and that they force the floors to repeat in either direction with vertical period eight. The gap argument must show that teeth fill the inner gaps and that the actual outer gaps are the link channels of the local lemma, with the required spans and no alternative fillings. Within such a channel the lemma handles both floor-aligned and floor-straddling links (Figure 16), without rotating placed tiles; the reduction must identify the simultaneous phase tests across each pair of adjacent exposed sides with equality of their encoded colors. The equivalence requires both decoding a Wang plane tiling from a tiling by the six polycubes and assembling a tiling of $\mathbb Z^3$ from any Wang plane tiling.

- Prove that for a nonempty finite set $W$ of Wang tiles one can construct a meat, a jaw, a filler, a tooth and two links. Use a single fixed tooth; only the other five polycubes may depend on $W$ (Yang and Zhang, 2024, arXiv:2408.02196v1, §3.1, pp. 6–9).
- Prove that every tiling of $\mathbb{Z}^3$ by these six polycubes uses the meat (Yang and Zhang, 2024, arXiv:2408.02196v1, §3.2, p. 10).
- Show that, in every such tiling, exactly one tile position of each encoded strip (a copy of the meat) remains exposed between the two covering pieces (the jaws) (Yang and Zhang, 2024, arXiv:2408.02196v1, §3.2, p. 10).
- Prove that the unfinished scaffold of meat and jaws repeats vertically in both directions as in Figure 15. This does not require identical completed floors: connectors may cross levels (stated without proof in Yang and Zhang, 2024, arXiv:2408.02196v1, §3.2, pp. 10–11).
- Prove that copies of the fixed tooth fill the remaining gaps inside the jaws (stated without proof in Yang and Zhang, 2024, arXiv:2408.02196v1, §3.2, p. 11).
- Prove that the links fit the exposed gaps between neighbouring simulated tiles exactly when their facing colours agree (stated without proof in Yang and Zhang, 2024, arXiv:2408.02196v1, §3.2, p. 11).

## Sources

- C. Yang and Z. Zhang, "Undecidability of translational tiling of the 3-dimensional space with a set of 6 polycubes", *Proceedings of the American Mathematical Society* 153(8):3541–3554, 2025, doi:[10.1090/proc/17186](https://doi.org/10.1090/proc/17186); read in arXiv:2408.02196v1 ([arXiv](https://arxiv.org/abs/2408.02196v1)), whose numbering is used and whose published numbering and text were not checked: Theorem 4, stated in Section 1 and proved in Sections 2 and 3, and the open questions of Section 4.
- arXiv:2408.02196v1 (2024), read; published as C. Yang and Z. Zhang, *Proc. Amer. Math. Soc.* 153 (2025), 3541–3554. The step locators follow this version.
