# Odd-degree deletion on a bipartite graph: parity of the edge count

Let $G$ be a bipartite simple undirected graph on a vertex type $V$ with decidable equality
and adjacency. For any finite remaining set $S\subseteq V$, a legal turn removes one vertex
of odd degree in $G[S]$. The normal-play nimber is $|E(G[S])|\bmod 2$.
This also covers disconnected graphs and the empty position; isolated vertices are never
eligible under this rule.

## Sources

- O. Krüger, [*Analysis of Odd/odd vertex removal games on special graphs*](https://arxiv.org/pdf/1304.7997v1), arXiv:1304.7997v1 (30 April 2013), §2.1, Lemma 1 and Theorem 6, p. 5; the bipartition argument for finding a legal move is given here.
