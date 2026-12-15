# The sea-level simulation of the quadrant on the lamplighter group

This node covers the second construction of Bartholdi and Salo by which the Cayley graph $\mathcal L$ of the [lamplighter group](../../../../GroupTheory/group-rings/ore-condition-for-group-algebras/lamplighter.md) $L = \langle a, b \mid (a^n b^{-n})^2 \text{ for all } n \ge 1 \rangle$, for $S = \{a^{\pm1}, b^{\pm1}\}$ and taken without reversal, [simulates](simulations-of-labelled-graphs.md) a grid. Here $L$ is the semidirect product $\left(\bigoplus_{i \in \mathbb Z} \mathbb Z/2\right) \rtimes \mathbb Z$ of the linked page, with $a = (0, 1)$ and $b = (\delta_0, 1)$, where $\delta_0$ is $1$ at $0$ and $0$ elsewhere (the source's $b = da$ with $d = (\delta_0, 0)$, Section 4). A subshift of finite type $\Omega$ on $\mathcal L$, combining an SFT $\Omega_\leftrightarrow$ that marks $\langle a\rangle$ (Section 6.1) with a "sea level" SFT $\Omega_{\mathrm{sea}}$ that marks the vertices at height $0$ and binary trees above and below them, has exactly one configuration $\eta$ with the prescribed seed label at the identity (Lemma 6.9 of the source). A vertex at height $0$ encodes a point $(x, y)$ of the plane, with $x$ and $y$ read as binary expansions, and the steps $(x, y) \mapsto (x \pm 1, y)$ and $(x, y) \mapsto (x, y \pm 1)$ are additions with carry, which finite-state walks along the labels perform.

**Proposition (Bartholdi and Salo).** The graph $\mathcal L$ labelled by the configuration $\eta$ of Lemma 6.9 simulates the quadrant $\mathbb N \times \mathbb N$ (Proposition 6.10).

Where the source takes these graphs with their reversal, the form for the graphs taken without reversal, which the transfer theorem needs, follows by pulling the simulator back along the map from the path subdivision of the simulated grid's labelling graph without reversal to the one with reversal, as for the [comb simulation](comb-simulation-of-the-plane-on-the-lamplighter-group.md).

## Remarks

The source's claims beyond the statement above. "However, a simple change lets us directly simulate $\mathbb Z^2$ in $\mathcal L$." (Section 6.5, where integers are written as sequences eventually equal to $0101\cdots$ and the details are omitted.)

## Depends on

- [Simulations of labelled graphs](simulations-of-labelled-graphs.md)
- [Lamplighter group](../../../../GroupTheory/group-rings/ore-condition-for-group-algebras/lamplighter.md)

## Expansion

A complete expansion writes pages for the SFTs $\Omega_\leftrightarrow$, $\Omega_{\mathrm{sea}}$ and $\Omega$ with their exact patterns on tetrahedra (Sections 6.1–6.3), for the uniqueness of the seeded configuration (Lemma 6.9), and for the simulation of the quadrant with the labelling of the quadrant that the simulation uses (Proposition 6.10). The soficity results along the way (Propositions 6.4, 6.5, 6.7 and 6.8) go on separate pages. Combined with the theorem that [simulation transfers solvability of the tiling problem](simulation-transfers-solvability-of-the-tiling-problem.md), the proposition gives the source's second proof that [the seeded tiling problem on the lamplighter group is undecidable](lamplighter-seeded-tiling-problem-is-undecidable.md). That proof also needs the undecidability of the tiling problem of the quadrant, so a complete expansion links [quadrant tiling is undecidable](../quadrant-tiling/quadrant-tiling-is-undecidable.md), or the seeded quadrant form the source uses (Theorem 3.7 with Example 2.14), as a proof prerequisite of the second proof. The construction does not use the vertex-transitivity of $\mathcal L$ and is adapted to [Diestel–Leader graphs](seeded-tiling-problem-on-diestel-leader-graphs.md).

## Sources

- L. Bartholdi and V. Salo, "Simulations and the lamplighter group", *Groups, Geometry, and Dynamics* 16(4):1461–1514, 2022, doi:[10.4171/GGD/692](https://doi.org/10.4171/GGD/692); read as arXiv:2010.14299v2, whose numbering is used here: Section 4 (the generators $a$ and $b = da$); Section 6, Propositions 6.4, 6.5, 6.7 and 6.8, Lemma 6.9, Proposition 6.10 and Section 6.5; Section 3.2 (Theorem 3.7 and the quadrant after it) with Example 2.14; the summary of the proof of Theorem A in Section 1.
