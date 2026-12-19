# Ordered cut-flip width

Let $G=(V,E,<)$ be a nonempty finite simple undirected graph equipped with a strict total order. Fix a radius $r$ that is a nonnegative integer or $\infty$, and an integer $k\ge 1$. A move of width $k$ consists of an ordinary graph $k$-flip $H$ of $(V,E)$ and a set $S\subseteq V$ with $|S|\le k$. Give a pair of distinct vertices a weight-zero edge if the closed order interval between them misses $S$. Give each remaining edge of $H$ weight one, and include no other edges.

The flipper announces such a move each round, always relative to the original graph. After the first announcement, the runner chooses any vertex. After each later announcement, the runner may stay put or follow a path of total weight at most $r$ in the preceding round’s weighted graph; $r=\infty$ imposes no weight bound. The flipper wins if the runner’s vertex is isolated in the newly announced weighted graph, counting edges of either weight. Otherwise the runner wins by avoiding isolation indefinitely. The radius-$r$ ordered cut-flip width $\operatorname{fw}^{<}_r(G)$ is the least $k$ for which the flipper has a winning strategy.

## Depends on

- [Flip-width](../flip-width.md)

## Proof depends on

None.

## Sources

- S. Toruńczyk, "Flip-width: Cops and Robber on dense graphs", FOCS (2023), doi:10.1109/FOCS57990.2023.00045; full version arXiv:2302.00352v3, Section 7, "Ordered flip-width", pp. 29–30.
