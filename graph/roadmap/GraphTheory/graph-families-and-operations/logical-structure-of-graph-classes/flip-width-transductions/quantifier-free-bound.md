# The quantifier-free interpretation bound

Let $r,c\ge 1$ be integers, $G$ a finite simple graph with one of $c$ colors assigned to each vertex, and $\varphi(x,y)$ a quantifier-free formula using equality, adjacency and the color predicates. Join distinct $u,v$ in $\varphi(G)$ if $\varphi(u,v)$ or $\varphi(v,u)$ holds in $G$. Then

$$
\mathrm{fw}_r(\varphi(G))\le c\,\mathrm{fw}_r(G).
$$

Thus the radius does not grow, and the interpretation bound admits $T_0(k)=k$.

## Depends on

- [Flip-width](../flip-width.md)
- [First-order transductions of graph classes](../first-order-transduction-of-graph-classes.md)

## Proof depends on

- [Transferring a flipper strategy along short paths](strategy-transfer.md)

## Sources

- S. Toruńczyk, “Flip-width: Cops and Robber on dense graphs,” FOCS 2023. Full version, arXiv:2302.00352v3, Theorem 8.2 (the $q=0$ clause), the rank-zero bound after Corollary 8.7, and the part-and-color construction in Lemma H.3.
