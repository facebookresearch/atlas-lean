# Large well-linked sets give infinite-radius hideouts

Let $G$ be a finite simple graph and let $k$ be a positive integer. A subset $U\subseteq V(G)$ is well-linked if, for every bipartition $V(G)=A\sqcup B$ into nonempty sides, the cut-rank of $(A,B)$ is at least $\min(|A\cap U|,|B\cap U|)$. If $U$ is well-linked and $|U|>3k$, then in every $k$-flip of $G$ at most $k$ vertices of $U$ belong to connected components containing at most $k$ vertices of $U$. Components are taken in the entire flipped graph, and each vertex counts itself.

## Depends on

- [Flip-width](../flip-width.md)
- [Cut-rank function](../../../planar-graphs-and-minors/rank-width-and-vertex-minors/cut-rank.md)

## Proof depends on

- [A high cut-rank forces a crossing edge after a flip](high-cut-rank-survives-flips.md)

## Sources

- S. Toruńczyk, "Flip-width: Cops and Robber on dense graphs", FOCS (2023), arXiv:2302.00352v3, §5.3, Lemma 5.19 and preceding definition, p. 24; proof in Appendix D, pp. 59–60.
