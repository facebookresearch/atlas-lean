# Cop-width between admissibility and weak coloring numbers

Let $r$ be a natural number and $G$ a finite simple graph. Then $\operatorname{copwidth}_r(G) \le \operatorname{wcol}_{2r}(G) + 1$, and if $G$ has at least one vertex, then also $\operatorname{adm}_r(G) + 1 \le \operatorname{copwidth}_r(G)$. Here $\operatorname{copwidth}_r$ is the [radius-$r$ cop-width](cop-width.md), $\operatorname{wcol}_{2r}$ the [weak $2r$-coloring number](weak-coloring-number.md) and $\operatorname{adm}_r$ the [$r$-admissibility](admissibility.md).

## Depends on

- [Cop-width at a radius](cop-width.md)
- [Weak coloring number](weak-coloring-number.md)
- [Admissibility](admissibility.md)

## Proof depends on

None.

## Expansion

A good expansion adds a page stating that a graph with at least one vertex has $\operatorname{adm}_r(G) \ge d$ exactly when some nonempty set $X$ of its vertices has, at each $v \in X$, $d$ paths with at most $r$ edges from $v$ to vertices of $X$ other than $v$, any two of which share only $v$.

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023 (not read; unverified); read in arXiv:2302.00352v3: Theorem 4.5, p. 17, and its proof, pp. 17–18.
