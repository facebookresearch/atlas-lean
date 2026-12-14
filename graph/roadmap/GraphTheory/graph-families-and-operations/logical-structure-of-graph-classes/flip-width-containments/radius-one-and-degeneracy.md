# Radius-one flip-width and degeneracy

A class $\mathcal C$ of finite simple graphs has bounded degeneracy if and only if it is weakly sparse and there is a constant $k$ such that $\mathrm{fw}_1(G)\le k$ for every $G\in\mathcal C$.

For the forward direction, choose a vertex order with at most $d$ earlier neighbors per vertex. At the runner's vertex $v$, isolate $v$ and all its earlier neighbors. To isolate a set $S$ of at most $d+1$ vertices, give each its own part and group the remaining vertices by their neighborhoods in $S$. Flipping just the complete pairs incident with these singletons deletes exactly the edges incident with $S$, using at most $d+1+2^{d+1}$ parts. At radius one any runner who escapes must therefore move to a later vertex: even the previous flip only deleted edges. This cannot continue in a finite order. Also, every class of degeneracy at most $d$ excludes $K_{d+1,d+1}$ as a subgraph (§6.1).

In the reverse direction, excluding $K_{t,t}$ makes a radius-one width bound force a low-degree vertex in every nonempty induced subgraph.

## Depends on

- [Degenerate graph](../../../graph-coloring/part-01/degeneracy-and-greedy-coloring/is-degenerate.md)
- [Weak sparsity](weak-sparsity.md)
- [Flip-width](../flip-width.md)

## Proof depends on

- [Degenerate graphs have degeneracy orderings](../../../graph-coloring/part-01/degeneracy-and-greedy-coloring/exists-degeneracy-ordering.md)
- [Isolating vertices by a flip](../flip-width-isolating-vertices.md)
- [Flip-width does not increase on induced subgraphs](../flip-width-induced-subgraphs.md)
- [Radius-one flip-width bounds degeneracy in biclique-free graphs](radius-one-flip-width-bounds-degeneracy.md)

## Expansion

1. Prove the reverse implication from [Radius-one flip-width bounds degeneracy in biclique-free graphs](radius-one-flip-width-bounds-degeneracy.md) and [induced-subgraph monotonicity](../flip-width-induced-subgraphs.md), through [Mutual near-twins from radius-one flip-width](radius-one-mutual-near-twins.md).

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023; full version arXiv:2302.00352v3, Theorem 2.5(1), Theorem 4.4, Lemma 5.5 and Theorem 6.1.
