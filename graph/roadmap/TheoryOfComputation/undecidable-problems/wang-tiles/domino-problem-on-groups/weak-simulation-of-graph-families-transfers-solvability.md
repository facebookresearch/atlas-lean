# Weak simulation of graph families transfers solvability of the tiling problem

Use the notions of [simulations of labelled graphs](simulations-of-labelled-graphs.md). For a fixed graph $\mathcal A$ and a family $\Gamma$ of $\mathcal A$-labelled graphs, the *tiling problem* for $\Gamma$ asks, given a finite $\mathcal A$-labelled graph $\mathcal F$, whether some $\mathcal G \in \Gamma$ admits a morphism of $\mathcal A$-labelled graphs $\mathcal G \to \mathcal F$; it is *solvable* if some algorithm decides it. A labelled graph $\mathcal G$ *weakly maps* to a labelled graph $\mathcal H$ (with the same labelling graph) if every finite subgraph of $\mathcal G$ admits a morphism of labelled graphs to $\mathcal H$.

**Theorem (Bartholdi and Salo).** Let $\Gamma$ be a family of $\mathcal A$-labelled graphs and $\Delta$ a family of $\mathcal B$-labelled graphs, and let $\mathcal S$ be a finite $(\mathcal A, \mathcal B)$-simulator such that

1. for every $\mathcal H \in \Delta$ there is $\mathcal G \in \Gamma$ such that $\mathcal G \rtimes \mathcal S$ is weakly étale and weakly maps to $\mathcal H$, and
2. for every $\mathcal G \in \Gamma$ there is $\mathcal H \in \Delta$ that weakly maps to $\mathcal G \rtimes \mathcal S$.

If the tiling problem for $\Gamma$ is solvable, then the tiling problem for $\Delta$ is solvable.

## Depends on

- [Simulations of labelled graphs](simulations-of-labelled-graphs.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof sketch

As for [single graphs](simulation-transfers-solvability-of-the-tiling-problem.md), an instance $\mathcal F$ for $\Delta$ is turned into the finite instance $\mathcal F^{\mathcal S}$ for $\Gamma$. If some $\mathcal G \in \Gamma$ maps to $\mathcal F^{\mathcal S}$, then $\mathcal G \rtimes \mathcal S$ maps to $\mathcal F$, so every finite subgraph of the graph $\mathcal H$ of condition 2 maps to $\mathcal F$, and by compactness, $\mathcal F$ being finite, $\mathcal H$ maps to $\mathcal F$. Conversely, if some $\mathcal H \in \Delta$ maps to $\mathcal F$, condition 1 gives $\mathcal G \in \Gamma$ all of whose finite subgraphs $\mathcal G'$ have $\mathcal G' \rtimes \mathcal S$ mapping to $\mathcal F$, hence $\mathcal G'$ mapping to $\mathcal F^{\mathcal S}$, and compactness gives a morphism $\mathcal G \to \mathcal F^{\mathcal S}$.

## Sources

- L. Bartholdi and V. Salo, "Simulations and the lamplighter group", *Groups, Geometry, and Dynamics* 16(4):1461–1514, 2022, doi:[10.4171/GGD/692](https://doi.org/10.4171/GGD/692); read as arXiv:2010.14299v2, whose numbering is used here: Definitions 3.3 (the tiling problem of a family) and 3.5 (weakly maps), and Theorem 3.6.
