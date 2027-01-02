# Smooth map between manifolds

Let $M$ and $M'$ be charted spaces modelled on $H$ and $H'$, with models with corners $I:H\to E$ and $I':H'\to E'$ into normed spaces over a nontrivially normed field $𝕜$. Let $n$ be a natural number, $\infty$ or $\omega$. A map $f:M\to M'$ is of class $C^n$ when, at every point $x$, it is continuous and the composite $I'\circ\varphi'\circ f\circ\varphi^{-1}\circ I^{-1}$ is $C^n$ within the range of $I$ at $I(\varphi(x))$. Here $\varphi$ and $\varphi'$ are the preferred charts at $x$ and $f(x)$. The variants at a point, within a set at a point, and on a set are defined in the same way.

## Idea

To decide whether a map between manifolds is differentiable, read it in coordinates. Charts turn a neighbourhood of $x$ and one of $f(x)$ into pieces of normed spaces, and there ordinary calculus applies. Continuity is required separately: it makes $f$ send points near $x$ into the domain of the chart at $f(x)$, so that the coordinate expression really describes $f$ near $x$. Working "within the range of $I$" handles boundaries and corners, where the model is a half-space or a quadrant rather than the whole space. When $M$ and $M'$ are $C^n$ manifolds, the answer does not depend on which compatible charts are used.

The basic rules match calculus: the identity is $C^n$, composites of $C^n$ maps are $C^n$, a pair of $C^n$ maps gives a $C^n$ map into the product, charts are $C^n$ on their domains, and between normed spaces the notion is the usual one. Example: $t\mapsto(\cos t,\sin t)$ is a smooth map from $\mathbb R$ to the circle.

## Statements

- [Map of class C^n between charted spaces](map-of-class-cn.md) — the main definition.
- [Map of class C^n at a point](map-of-class-cn-at-a-point.md) — the pointwise version.
- [Map of class C^n within a set at a point](map-of-class-cn-within-a-set-at-a-point.md) — the basic definition the others are built from.
- [Map of class C^n on a set](map-of-class-cn-on-a-set.md) — the version on a subset.
- [Class C^n at a point in extended charts](class-cn-at-a-point-in-extended-charts.md) — the pointwise definition unfolded in coordinates.
- [The identity map is C^n](identity-map-is-cn.md) — a basic example.
- [Composition of C^n maps](composition-of-cn-maps.md) — stability under composition.
- [Pairing of C^n maps into a product](pairing-of-cn-maps-into-a-product.md) — maps into products.
- [Charts are C^n on their domains](charts-are-cn-on-their-domains.md) — charts of a C^n manifold.
- [C^n maps between normed spaces](cn-maps-between-normed-spaces.md) — agreement with the usual notion.
- [Smoothness and differentiability of every finite order](smoothness-at-every-finite-order.md)

## Sources

- Mathlib, [`ContMDiff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/ContMDiff/Defs.lean#L211 "ContMDiff"), with the pointwise and within-a-set variants in the same file.
