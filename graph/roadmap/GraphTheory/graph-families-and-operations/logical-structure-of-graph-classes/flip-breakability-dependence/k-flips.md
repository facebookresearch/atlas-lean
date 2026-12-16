# Flips on a bounded vertex partition

Let $G$ and $H$ be simple undirected graphs on the same vertex set $V$, and let $k \ge 0$. Give every vertex $u$ a label $\lambda(u) \in \{0, \dots, k-1\}$ and choose a symmetric relation $F$ on labels. The graph $H$ is the flip of $G$ by $(\lambda, F)$ when, for all distinct $u, v$, the vertices $u$ and $v$ are adjacent in $H$ exactly when one, but not both, of the following holds: $u$ and $v$ are adjacent in $G$, or $(\lambda(u), \lambda(v)) \in F$. So a chosen pair of labels complements the adjacency between the vertices carrying them, and every other adjacency is unchanged; no vertex is adjacent to itself in $H$.

A *$k$-flip* of $G$ is a graph $H$ that is the flip of $G$ by some labelling with at most $k$ labels and some symmetric relation on them. Labels need not all occur, so the label classes that occur form a partition of $V$ into at most $k$ parts, and every partition into at most $k$ parts arises this way. A diagonal pair $(i, i)$ may be chosen: it complements the edges among distinct vertices with label $i$. The bound $k$ counts labels, not chosen pairs.

## Depends on

## Proof depends on

## Sources

- J. Dreier, N. Mählmann and S. Toruńczyk, *Flip-Breakability: A Combinatorial Dichotomy for Monadically Dependent Graph Classes*, [STOC 2024](https://doi.org/10.1145/3618260.3649739); [full version](https://arxiv.org/abs/2403.15201v2), Section 4, p. 15, “Graphs” and “Flips.”
