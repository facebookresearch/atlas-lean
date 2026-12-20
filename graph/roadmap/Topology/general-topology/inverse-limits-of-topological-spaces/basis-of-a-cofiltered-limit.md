# A basis from single projections of a cofiltered limit

Let $J$ be a nonempty cofiltered category. Suppose its objects form a type in universe $v$ and take topological spaces whose carriers lie in a universe of size at least $v$ (Mathlib uses $\max(v,u)$ for an ambient universe $u$). Let a diagram of such spaces indexed by $J$ have limit $L$ and projections $p_j:L\to X_j$. Give each $X_j$ a topological basis $\mathcal B_j$ containing $X_j$ and closed under binary intersections. Suppose the inverse image of every chosen basis element along each transition map is a chosen basis element in its source. Then the sets $p_j^{-1}(V)$, for all indices $j$ and all $V\in\mathcal B_j$, form a basis of $L$.

## Sources

Source: Mathlib, [`TopCat.isTopologicalBasis_cofiltered_limit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Category/TopCat/Limits/Cofiltered.lean#L40 "TopCat.isTopologicalBasis_cofiltered_limit").
