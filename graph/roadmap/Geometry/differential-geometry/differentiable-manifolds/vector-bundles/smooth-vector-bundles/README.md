# Smooth vector bundles

Let $k$ be a nontrivially normed field, $B$ a charted space with a model with corners $I_B$ on a normed $k$-space, and $E\to B$ a topological vector bundle whose model fibre is a normed $k$-space $F$. For $n\in\mathbb{N}\cup\{\infty,\omega\}$, $E$ is a $C^n$ vector bundle when its transition maps are $C^n$. That is, for any two trivializations $e,e'$ in its atlas, the coordinate change $b\mapsto e'_b\circ e_b^{-1}$ is $C^n$ on the overlap of their base sets, as a map into the space of continuous linear maps $F\to F$.

## Idea

A vector bundle is locally a product $U\times F$. Where two such local pictures overlap, one passes from one to the other by linear isomorphisms of $F$ that depend on the base point. Requiring this dependence to be $C^n$ is what lets one talk about $C^n$ sections and $C^n$ bundle maps.

The total space has natural charts, a trivialization followed by a chart of the base. In these charts the projection is smooth for any fibre bundle, and the zero section is smooth for any topological vector bundle; neither needs smooth transition maps.

Standard examples are trivial bundles $B\times F$, the tangent bundle of a manifold, and pullbacks of smooth bundles along smooth maps. The tangent bundle of a $C^{n+1}$ manifold is a $C^n$ vector bundle, and that of a smooth or analytic manifold is smooth or analytic. A Riemannian metric on a real vector bundle is an inner product on each fibre that varies smoothly with the base point.

## Statements

- [Vector bundle with Cⁿ transition maps](vector-bundle-with-cn-transition-maps.md)
- [Charts on the total space of a fibre bundle](charts-on-the-total-space-of-a-fibre-bundle.md) — the charts in which smoothness on the total space is measured.
- [The bundle projection is smooth](the-bundle-projection-is-smooth.md) — smoothness of the projection.
- [The zero section is smooth](the-zero-section-is-smooth.md) — smoothness of the zero section.
- [Pullback of a Cⁿ vector bundle](pullback-of-a-cn-vector-bundle.md) — a way to build new smooth bundles.
- [Cⁿ Riemannian metric on a vector bundle](cn-riemannian-metric-on-a-vector-bundle.md) — a fibrewise inner product varying $C^n$ with the base point, on a real vector bundle.

## In Mathlib

- [The coordinate changes $(x,v)\mapsto(x,A_x v)$ with $A_x$ and $A_x^{-1}$ varying $C^n$ form a structure groupoid](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/FiberwiseLinear.lean#L246 "contMDiffFiberwiseLinear").
- [The tangent bundle of a $C^{n+1}$ manifold is a $C^n$ vector bundle](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/Tangent.lean#L322 "TangentBundle.contMDiffVectorBundle"), with the smooth and analytic cases as instances.

## Sources

- Mathlib, [`Mathlib/Geometry/Manifold/VectorBundle/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/Basic.lean#L316 "ContMDiffVectorBundle").
- Mathlib, [`Mathlib/Geometry/Manifold/VectorBundle/Pullback.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/Pullback.lean#L38 "ContMDiffVectorBundle.pullback").
- Mathlib, [`Mathlib/Geometry/Manifold/VectorBundle/Riemannian.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/Riemannian.lean#L245 "Bundle.ContMDiffRiemannianMetric").
