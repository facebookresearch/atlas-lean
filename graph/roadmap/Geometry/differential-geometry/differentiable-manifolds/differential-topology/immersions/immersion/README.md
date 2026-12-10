# Immersion

Let $\mathbb{K}$ be a nontrivially normed field, let $n\in\mathbb{N}\cup\{\infty,\omega\}$, and let $E$ and $E'$ be normed $\mathbb{K}$-vector spaces carrying models with corners $I$ on $E$ (with model space $H$) and $J$ on $E'$ (with model space $G$). Let $M$ and $N$ be topological spaces with atlases of charts with values in $H$ and in $G$ respectively. A map $f:M\to N$ is a $C^n$ immersion when, for one normed space $F$ chosen once for all points, around every $x\in M$ and $f(x)$ there are charts of the maximal $C^n$ atlases, the first mapped by $f$ into the second, in which $f$ reads $u\mapsto L(u,0)$ for some continuous linear isomorphism $L:E\times F\to E'$.

## Idea

In charts an immersion keeps the source coordinates and sets the extra coordinates to zero. The charts may change from point to point; for a global immersion, the space of extra coordinates must be the same throughout.

## Statements

- [Immersions](immersion.md) — the main definition, at every point with one complement.
- [Immersion at a point](immersion-at-a-point.md) — the same normal form required at a single point.
- [The differential of an immersion has a left inverse](left-inverse-on-tangent-spaces.md)

## Background

- [Immersions in the sense of differentials](../../immersions-in-the-sense-of-differentials/README.md)

## Sources

- Mathlib, [`Manifold.IsImmersion`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Immersion.lean#L801 "Manifold.IsImmersion").
- Mathlib, [`Manifold.IsImmersionAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Immersion.lean#L190 "Manifold.IsImmersionAt").
