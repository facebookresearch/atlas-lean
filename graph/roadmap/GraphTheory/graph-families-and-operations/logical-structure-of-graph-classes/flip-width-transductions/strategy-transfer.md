# Transferring a flipper strategy along short paths

Let $G,H$ be finite simple graphs with $V(H)\subseteq V(G)$. Fix integers $k,\ell,s\ge 1$ and a radius $r\ge 1$ (also allowing $r=\infty$, with $rs=\infty$). Suppose each $k$-flip $G'$ of $G$ admits an $\ell$-flip $F(G')$ of $H$ in which every edge $uv$ satisfies $\operatorname{dist}_{G'}(u,v)\le s$. Then

$$
\mathrm{fw}_{rs}(G)\le k\quad\Longrightarrow\quad\mathrm{fw}_r(H)\le\ell.
$$

## Depends on

- [Flip-width](../flip-width.md)

## Sources

- S. Toruńczyk, “Flip-width: Cops and Robber on dense graphs,” FOCS 2023. Full version, arXiv:2302.00352v3, Section 5 (the flipper game) and Section 8.2, Lemma 8.11, equation (10).
