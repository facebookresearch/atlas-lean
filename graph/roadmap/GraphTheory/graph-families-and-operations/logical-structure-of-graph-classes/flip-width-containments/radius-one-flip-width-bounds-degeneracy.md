# Radius-one flip-width bounds degeneracy in biclique-free graphs

Let $G$ be a [finite simple graph](../../../planar-graphs-and-minors/graph-minors/fin-graph.md), and let $t\ge 1$ be an integer. Write $\deg(G)$ for its degeneracy, the least nonnegative integer $d$ for which $G$ is [$d$-degenerate](../../../graph-coloring/part-01/degeneracy-and-greedy-coloring/is-degenerate.md). If $G$ has no $K_{t,t}$ as a subgraph, then its [radius-one flip-width](../flip-width.md) satisfies

$$
\frac{\deg(G)}{2t^2}<\mathrm{fw}_1(G).
$$

Here $K_{t,t}$ is the complete bipartite graph with two parts of $t$ vertices.

## Depends on

- [Finite simple graph](../../../planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Degenerate graph](../../../graph-coloring/part-01/degeneracy-and-greedy-coloring/is-degenerate.md)
- [Weak sparsity](weak-sparsity.md)
- [Flip-width](../flip-width.md)

## Proof depends on

- [Near-twins](near-twins.md)
- [Mutual near-twins from radius-one flip-width](radius-one-mutual-near-twins.md)
- [Flip-width does not increase on induced subgraphs](../flip-width-induced-subgraphs.md)
- The characterization of degeneracy by degrees in nonempty induced subgraphs and the common-neighborhood biclique argument (§6.1, proof of Theorem 6.1).

## Expansion

In applying [Mutual near-twins from radius-one flip-width](radius-one-mutual-near-twins.md) with $b=t-1$ and $k=\mathrm{fw}_1(G)$ to a nonempty induced subgraph $H$, account for $|V(H)|\le (t-1)k$, where its order hypothesis is unavailable. Account for the empty graph and for $t=1$. The proof's auxiliary strict comparison $2k(t-1)^2+2t<2kt^2$ is false when $t=k=1$; retain the stated strict conclusion without relying on that comparison in this case.

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023, 663–700, doi:10.1109/FOCS57990.2023.00045; full version arXiv:2302.00352v3, §6.1, Theorem 6.1, first inequality and its proof.
