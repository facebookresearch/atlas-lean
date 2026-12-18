# Hideout in the flipper game

Let $G$ be a finite simple graph, let $k,d\ge 1$ be integers, and let $r$ be a positive integer or $\infty$. A set $U\subseteq V(G)$ is an $(r,k,d)$-hideout if $|U|>d$ and, in every $k$-flip $G'$ of $G$, at most $d$ vertices $v\in U$ can reach at most $d$ vertices of $U$ by paths of length at most $r$ in $G'$. Length is counted in edges, and the length-zero path counts $v$ itself. For $r=\infty$, reachability means membership in the same connected component.

## Depends on

- [Flip-width](../flip-width.md)

## Proof depends on

None.

## Sources

- Szymon Toruńczyk, "Flip-width: Cops and Robber on dense graphs", FOCS (2023), doi:10.1109/FOCS57990.2023.00045; full version arXiv:2302.00352v3, §5.2, Definition 5.15, p. 22.
