# Simulation transfers solvability of the tiling problem

Use the notions of [simulations of labelled graphs](simulations-of-labelled-graphs.md) and of the [tiling problem of a labelled graph](tiling-problem-of-a-labelled-graph.md). Graphs here are oriented, without reversal: the [simulator exponential](simulator-exponential-detects-maps-from-simulated-graphs.md) that the proof uses is defined for oriented graphs, as is the source's sink extension $\mathcal G^\sharp$.

**Theorem (Bartholdi and Salo).** Let $\mathcal A$ be a finite graph and $\mathcal B$ a graph, let $\mathcal G$ be an $\mathcal A$-labelled graph and $\mathcal H$ a $\mathcal B$-labelled graph. Suppose that $\mathcal G$ simulates $\mathcal H$ and that $\mathcal H$ is weakly étale. If the tiling problem for $\mathcal G$ is solvable, then the tiling problem for $\mathcal H$ is solvable.

Equivalently, if $\mathcal G$ simulates a weakly étale graph whose tiling problem is unsolvable, then the tiling problem for $\mathcal G$ is unsolvable.

The source leaves the finiteness of $\mathcal A$ implicit. Its proof needs it: for an infinite $\mathcal A$ the instance $\mathcal F^{\mathcal S}$ that the proof builds can be infinite.

## Depends on

- [Simulations of labelled graphs](simulations-of-labelled-graphs.md)
- [The tiling problem of a labelled graph](tiling-problem-of-a-labelled-graph.md)

## Proof depends on

- [The simulator exponential detects maps from simulated graphs](simulator-exponential-detects-maps-from-simulated-graphs.md)

## Proof sketch

Let $\mathcal S$ be a finite simulator with $\mathcal H \cong \mathcal G \rtimes \mathcal S$. Given an instance $\mathcal F$ for $\mathcal H$, compute the finite $\mathcal A$-labelled graph $\mathcal F^{\mathcal S}$ of the [simulator exponential](simulator-exponential-detects-maps-from-simulated-graphs.md). Since $\mathcal G \rtimes \mathcal S \cong \mathcal H$ is weakly étale, $\mathcal G$ maps to $\mathcal F^{\mathcal S}$ exactly when $\mathcal H$ maps to $\mathcal F$, so deciding the tiling problem for $\mathcal G$ on $\mathcal F^{\mathcal S}$ decides the tiling problem for $\mathcal H$ on $\mathcal F$.

## Sources

- L. Bartholdi and V. Salo, "Simulations and the lamplighter group", *Groups, Geometry, and Dynamics* 16(4):1461–1514, 2022, doi:[10.4171/GGD/692](https://doi.org/10.4171/GGD/692); read as arXiv:2010.14299v2, whose numbering is used here: Theorem 3.4 and its proof, which uses Lemma 2.16.
