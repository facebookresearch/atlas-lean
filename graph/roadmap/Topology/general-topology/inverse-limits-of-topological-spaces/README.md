# Inverse limits of topological spaces

Let $J$ be a nonempty cofiltered category. Suppose its objects form a type in universe $v$ and take topological spaces whose carriers lie in a universe of size at least $v$ (Mathlib uses $\max(v,u)$ for an ambient universe $u$). Let a diagram of such spaces indexed by $J$ have limit $L$ and projections $p_j:L\to X_j$. Give each $X_j$ a topological basis $\mathcal B_j$ containing $X_j$ and closed under binary intersections. Suppose the inverse image of every chosen basis element along each transition map is a chosen basis element in its source. Then the sets $p_j^{-1}(V)$, for all indices $j$ and all $V\in\mathcal B_j$, form a basis of $L$.

## Idea

A basic product neighbourhood normally imposes conditions at several indices. Cofilteredness lets one compare those finitely many conditions at one common index. Compatibility transports them there and closure under intersections combines them into a single test.

## Statements

- [A basis from single projections of a cofiltered limit (`TopCat.isTopologicalBasis_cofiltered_limit`)](basis-of-a-cofiltered-limit.md)
- [Inverse limit as compatible tuples](carrier.md) — Realizes the limit of an inverse system inside its product as the space of compatible tuples.
- [Membership in the inverse limit](mem-carrier-iff.md) — Spells out the equations a tuple must satisfy before one can use its coordinates as limit projections.
- [Elements of the inverse limit are compatible](proj-compat.md) — Gives the projection identities used to transport neighbourhood conditions between indices.
- [The inverse limit is closed](is-closed-carrier.md) — Adds Hausdorff hypotheses under which the compatible-tuples model is closed in the product.
- [The inverse limit of compact Hausdorff spaces is compact](is-compact-carrier.md) — Adds compactness of the factors to deduce compactness of their compatible-tuples space.
