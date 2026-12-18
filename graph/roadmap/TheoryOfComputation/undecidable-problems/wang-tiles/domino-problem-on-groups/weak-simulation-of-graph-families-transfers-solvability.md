# Weak simulation of graph families transfers solvability of the tiling problem

Use the notions of [simulations of labelled graphs](simulations-of-labelled-graphs.md) and of the [tiling problem of a labelled graph](tiling-problem-of-a-labelled-graph.md). Graphs here are oriented, without reversal: the [simulator exponential](simulator-exponential-detects-maps-from-simulated-graphs.md) that the proof uses is defined for oriented graphs, as is the source's sink extension $\mathcal G^\sharp$. A labelled graph $\mathcal G$ *weakly maps* to a labelled graph $\mathcal H$ (with the same labelling graph) if every finite subgraph of $\mathcal G$ admits a morphism of labelled graphs to $\mathcal H$.

**Theorem (Bartholdi and Salo).** Let $\mathcal A$ be a finite graph and $\mathcal B$ a graph, let $\Gamma$ be a family of $\mathcal A$-labelled graphs and $\Delta$ a family of $\mathcal B$-labelled graphs, and let $\mathcal S$ be a finite $(\mathcal A, \mathcal B)$-simulator such that

1. for every $\mathcal H \in \Delta$ there is $\mathcal G \in \Gamma$ such that $\mathcal G \rtimes \mathcal S$ is weakly étale and weakly maps to $\mathcal H$, and
2. for every $\mathcal G \in \Gamma$ there is $\mathcal H \in \Delta$ that weakly maps to $\mathcal G \rtimes \mathcal S$.

If the tiling problem for $\Gamma$ is solvable, then the tiling problem for $\Delta$ is solvable.

The source leaves the finiteness of $\mathcal A$ implicit. Its proof needs it: for an infinite $\mathcal A$ the instance $\mathcal F^{\mathcal S}$ that the proof builds can be infinite.

## Depends on

- [Simulations of labelled graphs](simulations-of-labelled-graphs.md)
- [The tiling problem of a labelled graph](tiling-problem-of-a-labelled-graph.md)

## Proof depends on

- [The simulator exponential detects maps from simulated graphs](simulator-exponential-detects-maps-from-simulated-graphs.md)

## Proof sketch

An instance $\mathcal F$ for $\Delta$ is turned into the finite instance $\mathcal F^{\mathcal S}$ for $\Gamma$ of the [simulator exponential](simulator-exponential-detects-maps-from-simulated-graphs.md). If some $\mathcal G \in \Gamma$ maps to $\mathcal F^{\mathcal S}$, then $\mathcal G \rtimes \mathcal S$ maps to $\mathcal F$ (item 1 of the lemma), so every finite subgraph of the graph $\mathcal H$ of condition 2 maps to $\mathcal F$, and by compactness, $\mathcal F$ being finite, $\mathcal H$ maps to $\mathcal F$. Conversely, if some $\mathcal H \in \Delta$ maps to $\mathcal F$, condition 1 gives $\mathcal G \in \Gamma$ such that, for every finite subgraph $\mathcal G'$ of $\mathcal G$, the finite subgraph $\mathcal G' \rtimes \mathcal S$ of $\mathcal G \rtimes \mathcal S$ maps to $\mathcal H$, hence to $\mathcal F$. As a subgraph of $\mathcal G \rtimes \mathcal S$ it is weakly étale, so $\mathcal G'$ maps to $\mathcal F^{\mathcal S}$ (item 2), and compactness gives a morphism $\mathcal G \to \mathcal F^{\mathcal S}$.

## Sources

- L. Bartholdi and V. Salo, "Simulations and the lamplighter group", *Groups, Geometry, and Dynamics* 16(4):1461–1514, 2022, doi:[10.4171/GGD/692](https://doi.org/10.4171/GGD/692); read as arXiv:2010.14299v2, whose numbering is used here: Definition 3.5 (weakly maps) and Theorem 3.6 with its proof, which uses Lemma 2.16.
