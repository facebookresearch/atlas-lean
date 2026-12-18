# Atomic flips

Let $G$ be a simple undirected graph. An *atomic flip* $F=(A,B)$ is specified by two subsets of $V(G)$, which need not be disjoint. The graph $G\oplus F$ has the same vertices and no loops. For distinct vertices $u,v$, reverse their adjacency precisely when $u\in A$ and $v\in B$, or $u\in B$ and $v\in A$; otherwise leave it unchanged. Even if both tests hold, the pair is toggled only once. Thus $A=B$ complements the graph induced by $A$ and leaves every other pair alone.

For a finite set $\mathcal F$ of atomic flips, $G\oplus\mathcal F$ denotes the result of applying its flips successively. The order does not matter: a pair changes adjacency exactly when an odd number of the flips toggle it.

## Sources

- Gajarský et al., “Flipper Games for Monadically Stable Graph Classes,” ICALP 2023, doi:10.4230/LIPIcs.ICALP.2023.128, §2, “Flips,” p. 128:8.
