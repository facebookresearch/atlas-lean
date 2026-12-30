# The tiling problem of a labelled graph

Use the notions of [labelled graphs](labelled-graphs.md). Fix a graph $\mathcal A$. For an $\mathcal A$-labelled graph $\mathcal G$, the *tiling problem* for $\mathcal G$ is the decision problem: given a finite $\mathcal A$-labelled graph $\mathcal F$, decide whether $\mathrm{Hom}_{\mathcal A}(\mathcal G, \mathcal F)$ is nonempty. For a family $\Gamma$ of $\mathcal A$-labelled graphs, the *tiling problem* for $\Gamma$ asks, given a finite $\mathcal A$-labelled graph $\mathcal F$, whether $\mathrm{Hom}_{\mathcal A}(\mathcal G, \mathcal F)$ is nonempty for at least one $\mathcal G \in \Gamma$. Either problem is *solvable* if some algorithm decides it.

## Depends on

- [Labelled graphs](labelled-graphs.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Sources

- L. Bartholdi and V. Salo, "Simulations and the lamplighter group", *Groups, Geometry, and Dynamics* 16(4):1461–1514, 2022, doi:[10.4171/GGD/692](https://doi.org/10.4171/GGD/692); read as arXiv:2010.14299v2, whose numbering is used here: Section 3.2, Definition 3.3 (the tiling problem of a graph and of a family of graphs) and the definition of solvability that follows it.
