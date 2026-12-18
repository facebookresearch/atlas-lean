# Transducing finite graphs from induced obstructions

Let $\mathcal C$ be a class of simple undirected graphs. Fix an integer $r\ge1$. Suppose that for every integer $n\ge1$ some graph in $\mathcal C$ contains, as an induced subgraph, a flipped star, clique or half-graph $r$-crossing of order $n$ or a comparability grid of order $n$.

Then $\mathcal C$ is monadically independent: a single first-order transduction from $\mathcal C$ has every finite simple undirected graph among its outputs. No closure under induced subgraphs is assumed.

## Depends on

- [Flipped crossings and comparability grids](flipped-crossings-and-comparability-grids.md)
- [First-order transductions of graph classes](../first-order-transduction-of-graph-classes.md)
- [Monadic dependence of a graph class](../monadically-stable-and-monadically-dependent-classes.md)

## Proof depends on

- [Recovering adjacency from a colored flip](recovering-adjacency.md)

## Expansion

Separate the reduction to one family of unbounded orders, the recovery of a star crossing from the clique and half-graph variants, and the encoding of arbitrary bipartite graphs from stars and from grids. Include composition of transductions and the passage from bipartite outputs to all finite graphs.

## Sources

- J. Dreier, N. Mählmann and S. Toruńczyk, [*Flip-Breakability: A Combinatorial Dichotomy for Monadically Dependent Graph Classes*](https://arxiv.org/pdf/2403.15201v2), full version, arXiv:2403.15201v2 (2024), §12.6, Proposition 12.22 and its proof sketch, pp. 75–76, and §19.1, Definitions 19.2–19.3, p. 106. Conference edition: [STOC 2024](https://doi.org/10.1145/3618260.3649739), pp. 1550–1560, read in the open copy in the [TU Wien repository](https://repositum.tuwien.at/handle/20.500.12708/208531): Theorem 2.6, p. 1554, whose forward direction is this statement in contrapositive form, and §3, p. 1557.
