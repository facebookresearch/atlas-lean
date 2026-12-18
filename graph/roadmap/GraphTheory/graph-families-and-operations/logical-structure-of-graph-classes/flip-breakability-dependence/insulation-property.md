# Insulated sets and the insulation property

In a simple undirected graph $G$, a set $S\subseteq V(G)$ is $(h,k)$-insulated, for positive integers $h,k$, if some insulator of height $h$ and cost at most $k$ admits a bijection from $S$ to its column indices taking each vertex to a column whose first row contains that vertex.

A graph class $\mathcal C$ has the insulation property if for every integer $h\ge1$ there are $k_h\ge1$ and a function $N_h:\mathbb N\to\mathbb N$ such that for every $m\in\mathbb N$, $G\in\mathcal C$ and $W\subseteq V(G)$ with $|W|\ge N_h(m)$, some $(h,k_h)$-insulated subset of $W$ has size at least $m$. The number of colors is bounded independently of $m,G,W$.

## Depends on

- [Ordered and orderless insulators in a graph](grids-for-graph-insulation.md)

## Sources

- J. Dreier, N. Mählmann and S. Toruńczyk, [*Flip-Breakability: A Combinatorial Dichotomy for Monadically Dependent Graph Classes*](https://arxiv.org/pdf/2403.15201v2), full version, arXiv:2403.15201v2 (2024), §5, Definition 5.1, p. 18 (positive height), and §7, Definitions 7.1–7.2, p. 25. Conference edition: [STOC 2024](https://doi.org/10.1145/3618260.3649739), pp. 1550–1560, read in the open copy in the [TU Wien repository](https://repositum.tuwien.at/handle/20.500.12708/208531): §3, p. 1556, which names the insulation property informally and defers its definition to the full version.
