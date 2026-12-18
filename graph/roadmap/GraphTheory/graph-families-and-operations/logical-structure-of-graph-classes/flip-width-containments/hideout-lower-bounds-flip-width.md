# A hideout gives a lower bound on flip-width

Let $G$ be a finite simple graph, let $k,d$ be positive integers, and let $r$ be a positive integer or $\infty$. For a graph $H$ on $V(G)$, let $B_H^r(v)$ be the vertices reachable from $v$ in $H$ by paths of length at most $r$, including the length-zero path. For $r=\infty$, this is the entire connected component of $v$. A set $U\subseteq V(G)$ is an $(r,k,d)$-hideout if $|U|>d$ and, for every $k$-flip $H$ of $G$, at most $d$ vertices $v\in U$ satisfy $|B_H^r(v)\cap U|\le d$. If $G$ has an $(r,k,d)$-hideout, then its radius-$r$ flip-width is greater than $k$.

## Depends on

- [Flip-width](../flip-width.md)

## Proof depends on

None.

## Sources

- S. Toruńczyk, "Flip-width: Cops and Robber on dense graphs", FOCS (2023), arXiv:2302.00352v3, §5.2, Definition 5.15 and Lemma 5.16, pp. 22–23.
