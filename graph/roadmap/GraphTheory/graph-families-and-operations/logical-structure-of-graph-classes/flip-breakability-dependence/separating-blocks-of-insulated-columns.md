# Flip-breakability by separating insulated column blocks

Let $\mathcal C$ be a class of simple undirected graphs with the insulation property. Then $\mathcal C$ is flip-breakable: for each integer $r\ge0$ there are a positive integer $k_r$ and thresholds $N_r(m)$ for $m\in\mathbb N$ such that whenever $G\in\mathcal C$ and $W\subseteq V(G)$ has size at least $N_r(m)$, some $k_r$-flip of $G$ separates two subsets of $W$ of size at least $m$ each. Separation means that no path of length at most $r$ in the entire flipped graph joins the two subsets.

## Depends on

- [The insulation property](insulation-property.md)
- [Flip-breakability at every radius](flip-breakability.md)
- [Flips on a bounded vertex partition](k-flips.md)

## Proof depends on

- [Insulator grids in graphs](grids-for-graph-insulation.md)

## Expansion

First supply the precise insulation definitions deferred in the proceedings. For positive radius, isolate the choice of two column blocks in an insulator of height $2r+1$, the bounded refinement of its colors, and the three adjacency controls in Claims 8.4–8.6. Then isolate the short-path argument in the coarsened grid and the passage from an insulated subset to the whole input set.

## Sources

- J. Dreier, N. Mählmann and S. Toruńczyk, [*Flip-Breakability: A Combinatorial Dichotomy for Monadically Dependent Graph Classes*](https://arxiv.org/pdf/2403.15201v2), full version, arXiv:2403.15201v2 (2024), §8.1, Proposition 8.1, Lemma 8.2 and Observation 8.7, pp. 28–31, with Observation 5.3, p. 20. Conference edition: [STOC 2024](https://doi.org/10.1145/3618260.3649739), pp. 1550–1560, read in the open copy in the [TU Wien repository](https://repositum.tuwien.at/handle/20.500.12708/208531): §3, Figure 5 and the paragraph after it, p. 1556, and the chain of implications on p. 1557, insulation property implies flip-breakability, proved in the full version.
