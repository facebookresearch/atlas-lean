# The seeded tiling problem on Diestel–Leader graphs is undecidable

This node covers the extension by Bartholdi and Salo of the [undecidability of the seeded tiling problem on the lamplighter group](lamplighter-seeded-tiling-problem-is-undecidable.md) to the Diestel–Leader graphs. For $p, q \ge 2$, let $\mathscr T_p$ and $\mathscr T_q$ be the $(p+1)$-regular and $(q+1)$-regular trees, each with a Busemann function; the Diestel–Leader graph $\mathrm{DL}(p, q)$ is their horocyclic product, a $(p+q)$-regular graph with a height morphism to $\mathbb Z$ in which each vertex has $p$ neighbours one level up and $q$ neighbours one level down. Up to the labelling of its edges, $\mathrm{DL}(2, 2)$ is the Cayley graph of the lamplighter group.

**Theorem (Bartholdi and Salo).** For all $p, q \ge 2$, the graph $\mathrm{DL}(p, q)$, labelled as in Section 7 of the source, has an undecidable seeded tiling problem (Theorem B and Theorem 7.1).

With the trivial labelling the seeded tiling problem of $\mathrm{DL}(p, q)$ is decidable for uninteresting reasons (Section 7), and the source conjectures that the unlabelled graph $\mathrm{DL}(p, q)$, with subshifts of finite type invariant under its automorphism group, has an undecidable seeded tiling problem (Conjecture 7.2).

## Depends on

- [Simulations of labelled graphs](simulations-of-labelled-graphs.md)
- [The tiling problem of a labelled graph](tiling-problem-of-a-labelled-graph.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Simulation transfers solvability of the tiling problem](simulation-transfers-solvability-of-the-tiling-problem.md)

## Expansion

A complete expansion writes a definition page for the labelled graph $\mathrm{DL}(p, q)$ of Section 7 (vertices described by sequences with a marker, as for the lamplighter group, and the edge labels the theorem uses), states the seeded tiling problem for it, and links the adaptation to $\mathrm{DL}(p, q)$ of the [sea-level construction](sea-level-simulation-of-the-quadrant-on-the-lamplighter-group.md) of Section 6, which with the theorem that simulation transfers solvability of the tiling problem gives Theorem 7.1.

## Sources

- L. Bartholdi and V. Salo, "Simulations and the lamplighter group", *Groups, Geometry, and Dynamics* 16(4):1461–1514, 2022, doi:[10.4171/GGD/692](https://doi.org/10.4171/GGD/692); read as arXiv:2010.14299v2, whose numbering is used here: Theorem B, Section 7, Theorem 7.1 and Conjecture 7.2.
