# Cartan fixed-point theorem in complete CAT(0) spaces

Every group $\Gamma$ acting by isometries on a complete $\mathrm{CAT}(0)$ metric space $(X, d)$ with a bounded orbit fixes a point in $X$ — specifically the circumcenter of that orbit — and the fixed-point set $\operatorname{Fix}(\Gamma)$ is nonempty, closed, and convex.

**Theorem (Cartan–Bruhat–Tits Fixed-Point Theorem).** Let $(X, d)$ be a **complete** $\mathrm{CAT}(0)$ metric space and let $\Gamma$ be a group acting on $X$ by isometries.

1. If $\Gamma$ has a bounded orbit $B = \Gamma \cdot x_0 \subseteq X$ (in particular, if $\Gamma$ is finite, or if $\Gamma$ is a compact topological group acting continuously by isometries), then $\Gamma$ fixes a point in $X$: namely, the unique circumcenter $c(B) \in X$ satisfies $g \cdot c(B) = c(B)$ for all $g \in \Gamma$.
2. Under the same bounded-orbit hypothesis, the fixed-point set $\operatorname{Fix}(\Gamma)$ of points $x \in X$ with $g \cdot x = x$ for all $g \in \Gamma$ is a nonempty closed convex (hence complete $\mathrm{CAT}(0)$ and contractible) subspace of $X$.

**Proof.** Since $B = \Gamma \cdot x_0$ is nonempty, bounded, and $\Gamma$-invariant ($g(B) = B$ for every $g \in \Gamma$), equivariance of the Bruhat–Tits circumcenter gives $g \cdot c(B) = c(g(B)) = c(B)$ for every $g \in \Gamma$, so $c(B) \in \operatorname{Fix}(\Gamma)$. Closedness of $\operatorname{Fix}(\Gamma)$ follows from continuity of isometries. If $x, y \in \operatorname{Fix}(\Gamma)$, then every $g \in \Gamma$ sends the unique geodesic segment $[x, y]$ to a geodesic segment with the same endpoints $g(x) = x$ and $g(y) = y$, which by uniqueness of geodesics equals $[x, y]$ pointwise; hence $\operatorname{Fix}(\Gamma)$ is convex.

## Depends on

- [Bruhat–Tits circumcenter lemma](bruhat-tits-circumcenter-lemma.md)
- [Group action](../../../../GroupTheory/permutation-groups/group-actions/group-action.md)
- [CAT(0) space](../../../metric-geometry/nonpositive-curvature/cat-0-spaces/is-catzero.md)

## Proof depends on

- [Bruhat–Tits circumcenter lemma](bruhat-tits-circumcenter-lemma.md)
- [Metric convexity, uniqueness of geodesics, and CN inequality in CAT(0) spaces](cat-0-comparison-and-metric-convexity.md)

## Sources

- Martin R. Bridson and André Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der mathematischen Wissenschaften 319, Springer, 1999, [DOI 10.1007/978-3-662-12494-9](https://doi.org/10.1007/978-3-662-12494-9), Chapter II.2, Corollary II.2.8.
