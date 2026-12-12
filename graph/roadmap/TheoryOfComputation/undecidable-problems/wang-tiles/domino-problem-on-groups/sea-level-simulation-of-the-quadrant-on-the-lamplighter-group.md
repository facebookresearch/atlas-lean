# The sea-level simulation of the quadrant on the lamplighter group

This node covers the second construction of Bartholdi and Salo by which the Cayley graph $\mathcal L$ of the [lamplighter group](../../../../GroupTheory/group-rings/ore-condition-for-group-algebras/lamplighter.md) $L = \langle a, b \mid (a^n b^{-n})^2 \text{ for all } n \ge 1 \rangle$, for $S = \{a^{\pm1}, b^{\pm1}\}$, [simulates](simulations-of-labelled-graphs.md) a grid. A subshift of finite type $\Omega$ on $\mathcal L$, combining an SFT $\Omega_\leftrightarrow$ that marks $\langle a\rangle$ (Section 6.1) with a "sea level" SFT $\Omega_{\mathrm{sea}}$ that marks the vertices at height $0$ and binary trees above and below them, has exactly one configuration $\eta$ with the prescribed seed label at the identity (Lemma 6.9 of the source). A vertex at height $0$ encodes a point $(x, y)$ of the plane, with $x$ and $y$ read as binary expansions, and the steps $(x, y) \mapsto (x \pm 1, y)$ and $(x, y) \mapsto (x, y \pm 1)$ are additions with carry, which finite-state walks along the labels perform.

**Proposition (Bartholdi and Salo).** The graph $\mathcal L$ labelled by the configuration $\eta$ of Lemma 6.9 simulates the quadrant $\mathbb N \times \mathbb N$ (Proposition 6.10). A variant of the construction, with integers written as sequences eventually equal to $0101\cdots$, simulates the plane $\mathbb Z^2$ directly (Section 6.5).

## Depends on

- [Simulations of labelled graphs](simulations-of-labelled-graphs.md)
- [Lamplighter group](../../../../GroupTheory/group-rings/ore-condition-for-group-algebras/lamplighter.md)

## Expansion

A complete expansion writes pages for the SFTs $\Omega_\leftrightarrow$, $\Omega_{\mathrm{sea}}$ and $\Omega$ with their exact patterns on tetrahedra (Sections 6.1–6.3), for the uniqueness of the seeded configuration (Lemma 6.9), and for the simulation of the quadrant with the labelling of the quadrant that the simulation uses (Proposition 6.10). The soficity results along the way (Propositions 6.4, 6.5, 6.7 and 6.8) are separate pages. Combined with the theorem that [simulation transfers solvability of the tiling problem](simulation-transfers-solvability-of-the-tiling-problem.md), the proposition gives the source's second proof that [the seeded tiling problem on the lamplighter group is undecidable](lamplighter-seeded-tiling-problem-is-undecidable.md). The construction does not use the vertex-transitivity of $\mathcal L$ and is adapted to [Diestel–Leader graphs](seeded-tiling-problem-on-diestel-leader-graphs.md).

## Sources

- L. Bartholdi and V. Salo, "Simulations and the lamplighter group", *Groups, Geometry, and Dynamics* 16(4):1461–1514, 2022, doi:[10.4171/GGD/692](https://doi.org/10.4171/GGD/692); read as arXiv:2010.14299v2, whose numbering is used here: Section 6, Propositions 6.4, 6.5, 6.7 and 6.8, Lemma 6.9, Proposition 6.10 and Section 6.5; the summary of the proof of Theorem A in Section 1.
