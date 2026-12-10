# Smooth manifold

A manifold is smooth if the changes between its charts are smooth on their overlaps. More generally, let $M$ be a topological space charted on a topological space $H$, and let $I:H\to E$ be a model with corners in a normed vector space $E$ over a nontrivially normed field $k$. For any two charts in the atlas, express the coordinate change and its inverse in $E$ using $I$. The atlas makes $M$ a $C^n$ manifold when each of these maps is $C^n$ over $k$ on its own domain. The order $n$ may be a nonnegative integer, $\infty$ (smooth), or $\omega$ (analytic).

## Idea

A chart gives local coordinates, but it is not the only chart around a point. The regularity condition tells you how smoothly one set of coordinates depends on another. It is tested only where both charts apply, even when the model has a boundary.

## Statements

- [Smooth manifolds and the order of differentiability](manifold-of-smoothness-class-n.md) — the atlas condition, including the smooth case.
- [Groupoid of C^n coordinate changes](groupoid-of-cn-coordinate-changes.md) — the allowed transitions.
- [Maximal atlas of a manifold](maximal-atlas-of-a-manifold.md) — the charts compatible with the given atlas.
- [Product of two manifolds](product-of-two-manifolds.md)
- [Disjoint union of two manifolds](disjoint-union-of-two-manifolds.md)
- [Tangent space at a point](tangent-space-at-a-point.md)

## Background

- [Model with corners](../model-with-corners/README.md)

## Sources

Source: Mathlib, [`IsManifold`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IsManifold/Basic.lean#L777 "IsManifold").
