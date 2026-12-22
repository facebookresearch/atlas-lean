# Flips on a bounded vertex partition

Let $G$ be a simple undirected graph. Choose a partition $\mathcal P$ of its vertex set and a symmetric relation $F\subseteq\mathcal P\times\mathcal P$. Write $P(u)$ for the part containing $u$. The flip of $G$ specified by $(\mathcal P,F)$ is the graph $H$ on the same vertices with the following rule for distinct $u,v$: if $(P(u),P(v))\in F$, they are adjacent in $H$ exactly when they are nonadjacent in $G$; otherwise their adjacency is unchanged.

A *$k$-flip* is any such $H$ with $|\mathcal P|\le k$. A diagonal pair $(P,P)$ is allowed: choosing it complements the edges among distinct vertices of $P$, without introducing loops. The bound $k$ counts parts, not pairs chosen for complementation.

## Depends on

## Proof depends on

## Sources

- J. Dreier, N. Mählmann and S. Toruńczyk, *Flip-Breakability: A Combinatorial Dichotomy for Monadically Dependent Graph Classes*, [STOC 2024](https://doi.org/10.1145/3618260.3649739); [full version](https://arxiv.org/abs/2403.15201v2), Section 4, “Graphs” and “Flips.”
