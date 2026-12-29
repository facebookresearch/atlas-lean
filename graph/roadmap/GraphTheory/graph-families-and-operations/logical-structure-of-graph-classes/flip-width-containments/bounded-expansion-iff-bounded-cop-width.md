# Bounded expansion is bounded cop-width at every finite radius

A class $\mathcal C$ of finite simple graphs is of [bounded expansion](shallow-topological-density.md) exactly when, for every nonnegative integer $r$, there is an integer $c_r$ with $\operatorname{copwidth}_r(G) \le c_r$ for every $G \in \mathcal C$, where $\operatorname{copwidth}_r$ is the [radius-$r$ cop-width](cop-width.md). The bound $c_r$ may depend on $r$.

## Depends on

- [Bounded expansion via shallow topological minors](shallow-topological-density.md)
- [Cop-width at a radius](cop-width.md)

## Proof depends on

None yet; see the expansion.

## Expansion

A good expansion adds pages for:

- the weak $r$-coloring number $\operatorname{wcol}_r$ and the $r$-admissibility $\operatorname{adm}_r$ of a graph, both defined in the source by a total order of the vertices (§3.2, p. 14);
- Theorem 4.5: for every positive integer $r$, $\operatorname{copwidth}_r(G) \le \operatorname{wcol}_{2r}(G) + 1$ for every graph $G$, and $\operatorname{adm}_r(G) + 1 \le \operatorname{copwidth}_r(G)$ for every graph $G$ with at least one vertex (p. 17);
- the direction of Fact 3.4, which the source credits to Zhu, by which bounded expansion of a class bounds $\operatorname{wcol}_r$ on it for every $r$ (p. 14);
- the bound $\widetilde\nabla_{r-1}(G) \le 2 \operatorname{adm}_r(G)$ for every graph $G$ and every positive integer $r$ (from Fact 3.5, p. 14);
- the case $r = 0$: $\operatorname{copwidth}_0(G) \le 1$ for every graph $G$.

A good expansion states these as pages and links them here.

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023, 663–700, doi:10.1109/FOCS57990.2023.00045. Version read: arXiv:2302.00352v3, §3.2, the definitions of $\operatorname{wcol}_r$ and $\operatorname{adm}_r$ and Facts 3.4 and 3.5, p. 14; §4, Theorem 4.5 with its proof and Corollary 4.6, pp. 17–18. <https://arxiv.org/abs/2302.00352v3>
- Xuding Zhu, *Colouring graphs with bounded generalized colouring number*, Discrete Mathematics 309 (2009) 5562–5568 (not read; unverified).
