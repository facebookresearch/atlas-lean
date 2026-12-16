# Overlapping Yao graphs

Let $P$ be a finite set of distinct planar sites and $k$ a positive integer. Keep the same polar axis at every site. Put $\gamma=\lceil k/4\rceil\,2\pi/k$, the least multiple of $2\pi/k$ not below $\pi/2$.

For each $u\in P$ and each $0\leq j<k$, use the sector at $u$ with angles in $[2j\pi/k, 2j\pi/k+\gamma)$ modulo $2\pi$. If it contains another site, choose one of least Euclidean distance from $u$ and add the arc from $u$ to it; otherwise add no arc. Use consistent tie resolution. The chosen arcs form the **overlapping Yao graph** $OY_k(P)$. Distances in this graph use the undirected edges underlying the arcs, weighted by Euclidean length.

When $k>24$, the sector starts are spaced by $2\pi/k$ even though the sectors are wider. These sectors are not the disjoint sectors in the first stage of $YY_k$. When comparing selections with a trapezoidal Yao graph, use the same fixed priority order of other sites at each apex to resolve ties.

## Depends on

- [Directed Yao graphs on planar points](../directed-yao-graph.md), for translated left-closed sectors, distances and the selection rule.

## Sources

- J. Li and W. Zhan, [*Almost All Even Yao-Yao Graphs Are Spanners*](https://doi.org/10.4230/LIPIcs.ESA.2016.62), ESA 2016, §3, Definition 7, p. 62:6. Lemma 8 on that page uses this definition for $k>24$.
