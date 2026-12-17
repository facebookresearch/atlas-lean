# Tangent bundles

Let $M$ be a $C^1$ manifold with a model with corners $I$ on a normed space $E$ over a nontrivially normed field $k$. The tangent spaces $T_xM$, each a copy of $E$, form a topological vector bundle over $M$ with model fibre $E$. It is built from a vector bundle core indexed by the charts of $M$. The coordinate change from chart $\varphi_i$ to chart $\varphi_j$ at $x$ is the derivative of the transition map $\varphi_j\circ\varphi_i^{-1}$, read through $I$ and taken within the range of $I$, at the point that represents $x$.

## Idea

After a chart at $x$ is chosen, a tangent vector at $x$ is recorded by a vector of $E$. Changing the chart changes that vector by the derivative of the transition map. Gluing the trivial pieces (chart domain) $\times E$ along these linear maps gives the tangent bundle.

For $E$ itself, charted by the identity alone, every coordinate change is the identity and the tangent bundle is just $E\times E$. Only first derivatives of transition maps are involved, which is why a $C^1$ manifold is enough. On a $C^{n+1}$ manifold the bundle is moreover $C^n$.

## Statements

- [Coordinate changes of the tangent bundle](tangent-bundle-coordinate-changes.md) — the gluing data.
- [The tangent bundle is a vector bundle](tangent-bundle-is-a-vector-bundle.md) — the resulting vector bundle.

## Sources

- Mathlib, [`Mathlib/Geometry/Manifold/VectorBundle/Tangent.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/Tangent.lean#L88 "tangentBundleCore").
