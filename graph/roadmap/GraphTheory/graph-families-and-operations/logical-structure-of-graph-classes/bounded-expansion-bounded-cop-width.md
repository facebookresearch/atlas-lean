# Bounded expansion gives bounded cop-width at every finite radius

If a class $\mathcal C$ of finite simple graphs has [bounded expansion](flip-width-containments/shallow-topological-density.md), then for every natural number $r$ there is $c_r$ such that $\operatorname{copwidth}_r(G)\le c_r$ for every $G\in\mathcal C$. Here $\operatorname{copwidth}_r(G)$ is the least number of cops that win the radius-$r$ Cops and Robber game on $G$, as defined on [Bounding flip-width by cop-width](flip-width-cop-bound.md). The bound may depend on $r$; nothing is asserted for $r=\infty$.

## Proof

For $r\ge 1$, the [bound by the weak coloring number at radius $2r$](cop-width-weak-coloring-bound.md) gives $\operatorname{copwidth}_r\le\operatorname{wcol}_{2r}+1$, and [Zhu's characterization](../../graph-coloring/part-01/degeneracy-and-greedy-coloring/bounded-expansion-iff-bounded-weak-coloring-numbers.md) bounds $\operatorname{wcol}_{2r}$ on $\mathcal C$. For $r=0$ the robber never moves, so one cop that lands on his vertex wins on every nonempty graph.

## Depends on

- [Bounded expansion via shallow topological minors](flip-width-containments/shallow-topological-density.md)
- [Bounding flip-width by cop-width](flip-width-cop-bound.md)

## Proof depends on

- [Cop-width is at most the weak coloring number at twice the radius, plus one](cop-width-weak-coloring-bound.md)
- [Bounded expansion is bounded weak coloring numbers](../../graph-coloring/part-01/degeneracy-and-greedy-coloring/bounded-expansion-iff-bounded-weak-coloring-numbers.md)

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, published in FOCS 2023, pp. 663–700 (as cited on main at `GraphTheory/graph-families-and-operations/logical-structure-of-graph-classes/flip-width.md`); read in arXiv:2302.00352v3. In the numbering of arXiv v3: §4, Corollary 4.6 (the forward direction), obtained there from Theorem 4.5 and Fact 3.4, p. 17.
