# Flip-breakable vertex sets

Let $G$ be a simple undirected graph, $W$ a finite set of its vertices, and $r,k\in\mathbb N$. For a graph $H$ and a vertex set $A$, write $N^H_r(A)$ for the set of vertices of $H$ at distance at most $r$ from some vertex of $A$ in $H$, where the length of a path is its number of edges. The set $W$ is *$(r,k)$-flip-breakable* in $G$ if there are two disjoint sets $A,B\subseteq W$, each of size at least $\tfrac13|W|$, and a [$k$-flip](k-flips.md) $H$ of $G$ such that

$$
N^H_r(A)\cap N^H_r(B)=\emptyset .
$$

The source states the definition for any vertex set; this page takes $W$ finite. For $W=\emptyset$ the sets $A=B=\emptyset$ qualify, so the empty set is $(r,k)$-flip-breakable in $G$ whenever $G$ has a $k$-flip; for $k\ge1$, the graph $G$ itself is one.

## Depends on

- [Flips on a bounded vertex partition](k-flips.md)

## Proof depends on

None.

## Sources

- J. Dreier, N. Mählmann and S. Toruńczyk, *Flip-Breakability: A Combinatorial Dichotomy for Monadically Dependent Graph Classes*, [STOC 2024](https://doi.org/10.1145/3618260.3649739), pp. 1550–1560, Section 4, notation $N^H_r(A)$ (p. 1557); [full version](https://arxiv.org/abs/2403.15201v2), Section 4, paragraph “Graphs” (p. 15, path length and distance), and Section 8.1, definition before Lemma 8.2 (p. 28).
