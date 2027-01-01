# Admissibility bounds the shallow topological density

For every positive integer $r$ and every finite simple graph $G$, $\widetilde\nabla_{r-1}(G) \le 2\operatorname{adm}_r(G)$, where $\widetilde\nabla_{r-1}(G)$ is the largest average degree of a [shallow topological minor of $G$ at depth $r-1$](shallow-topological-density.md) and $\operatorname{adm}_r$ is the [$r$-admissibility](admissibility.md).

## Depends on

- [Bounded expansion via shallow topological minors](shallow-topological-density.md)
- [Admissibility](admissibility.md)

## Proof depends on

None.

## Expansion

A good expansion adds a page stating that a graph whose average degree is $s > 0$ has a subgraph of minimum degree greater than $s/2$, and a page stating that a graph with at least one vertex has $\operatorname{adm}_r(G) \ge d$ exactly when some nonempty set $X$ of its vertices has, at each $v \in X$, $d$ paths with at most $r$ edges from $v$ to vertices of $X$ other than $v$, any two of which share only $v$.

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023 (not read; unverified); read in arXiv:2302.00352v3: Fact 3.5, p. 14, its lower bound and the proof of that bound (stated there as the strict inequality $\widetilde\nabla_{r-1}(G)/2 < \operatorname{adm}_r(G)$, of which this page states the non-strict form).
