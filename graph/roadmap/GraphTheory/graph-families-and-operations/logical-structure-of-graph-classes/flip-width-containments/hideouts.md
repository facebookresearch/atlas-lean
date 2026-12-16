# Hideouts

Let $G$ be a [finite simple graph](../../../planar-graphs-and-minors/graph-minors/fin-graph.md), let $k,d\ge 1$ be integers, and let $r\in\mathbb N\cup\lbrace\infty\rbrace$, where $\mathbb N$ includes zero. For a graph $G'$ on $V(G)$, write $B^r_{G'}(v)$ for the set of vertices connected to $v$ by a path of length at most $r$ in $G'$; for $r=\infty$, there is no length bound.

A set $U\subseteq V(G)$ is an **$(r,k,d)$-hideout** if $|U|>d$ and, for every [$k$-flip](../flip-width-partition-flips.md) $G'$ of $G$,

$$
\left|\lbrace v\in U: |B^r_{G'}(v)\cap U|\le d\rbrace\right|\le d.
$$

## Depends on

- [Finite simple graph](../../../planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Partition flips of a graph](../flip-width-partition-flips.md)

## Proof depends on

None.

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023, 663–700, doi:10.1109/FOCS57990.2023.00045; full version arXiv:2302.00352v3, §5.2, Definition 5.15.
