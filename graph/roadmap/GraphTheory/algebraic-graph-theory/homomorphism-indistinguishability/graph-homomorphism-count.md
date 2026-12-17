# Graph homomorphism count

Let $K$ and $G$ be finite undirected graphs without parallel edges; a vertex may have a loop. The **homomorphism count** $\hom(K,G)$ is the number of maps $f:V(K)\to V(G)$ such that $u\sim_K v$ implies $f(u)\sim_G f(v)$ for every $u,v\in V(K)$. Each vertex map counts once. The maps need not be injective and need not preserve nonadjacency.

For example, if $K$ is a single vertex without a loop, its image can be any vertex of $G$, so $\hom(K,G)=|V(G)|$.

## Depends on

- [Finite simple graph](../../planar-graphs-and-minors/graph-minors-and-width-parameters/graph-minors/fin-graph.md)

## Background

- [Homomorphism density counts homomorphisms](../../random-graphs/graph-limits/hom-density-adj-weight.md): the normalized count for finite simple graphs.

## Sources

- L. Mančinska and D. E. Roberson, “Quantum isomorphism is equivalent to equality of homomorphism counts from planar graphs,” [FOCS 2020, pp. 661–672](https://doi.org/10.1109/FOCS46700.2020.00067). In [arXiv:1910.06958v2](https://arxiv.org/abs/1910.06958v2), see §2.1, Definition 2.1; the notation before Lemma 6.11; and the single-vertex example immediately before Lemma 7.10.
