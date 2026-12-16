# Radius-one flip-width bounds degeneracy in biclique-free graphs

Let $G$ be a [finite simple graph](../../../planar-graphs-and-minors/graph-minors/fin-graph.md), and let $t\ge 1$ be an integer. Write $\deg(G)$ for its degeneracy, the least nonnegative integer $d$ for which $G$ is [$d$-degenerate](../../../graph-coloring/part-01/degeneracy-and-greedy-coloring/is-degenerate.md). Write $K_{t,t}$ for the complete bipartite graph on two disjoint sets of $t$ vertices each, in which two vertices are adjacent exactly when they lie in different sets. If $G$ has no $K_{t,t}$ as a subgraph, then its [radius-one flip-width](../flip-width.md) satisfies

$$
\frac{\deg(G)}{2t^2}<\mathrm{fw}_1(G).
$$

## Depends on

- [Finite simple graph](../../../planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Degenerate graph](../../../graph-coloring/part-01/degeneracy-and-greedy-coloring/is-degenerate.md)
- [Weak sparsity](weak-sparsity.md)
- [Flip-width](../flip-width.md)

## Proof depends on

- [Near-twins](near-twins.md)
- [Mutual near-twins from radius-one flip-width](radius-one-mutual-near-twins.md)
- [Flip-width does not increase on induced subgraphs](../flip-width-induced-subgraphs.md)

## Expansion

- Prove that, with $k=\mathrm{fw}_1(G)$, every nonempty induced subgraph $H$ of $G$ with $|V(H)|\le (t-1)k$ has a vertex of degree less than $2kt^2$ in $H$ (not covered in Toruńczyk, 2024, arXiv:2302.00352v3, §6.1, proof of Theorem 6.1).
- Prove that $\deg(G)/(2t^2)<\mathrm{fw}_1(G)$ when $G$ is the empty graph or $t=1$ (not covered in Toruńczyk, 2024, arXiv:2302.00352v3, §6.1, proof of Theorem 6.1).

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023, 663–700, doi:10.1109/FOCS57990.2023.00045; full version arXiv:2302.00352v3, §6.1, Theorem 6.1, first inequality and its proof.
- Toruńczyk, arXiv:2302.00352v3 (2024), read; published as the work cited above.
