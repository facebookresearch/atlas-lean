# Submersion

Let $\mathbb{K}$ be a nontrivially normed field, let $n\in\mathbb{N}\cup\{\infty,\omega\}$, and let $E$ and $E'$ be normed $\mathbb{K}$-vector spaces carrying models with corners $I$ on $E$ (with model space $H$) and $J$ on $E'$ (with model space $G$). Let $M$ and $N$ be topological spaces with atlases of charts with values in $H$ and in $G$ respectively. A map $f:M\to N$ is a $C^n$ submersion when, for one normed space $F$ chosen once for all points, around every $x\in M$ and $f(x)$ there are charts of the maximal $C^n$ atlases, the first mapped by $f$ into the second, in which $f$ reads $u\mapsto\mathrm{pr}_1(L(u))$ for some continuous linear isomorphism $L:E\to E'\times F$.

## Idea

The projection normal form distinguishes the coordinates visible in the target from the coordinates it forgets. For a global submersion, the space of forgotten coordinates is chosen once for the whole map.

## Statements

- [Submersions](submersion.md) — the main definition, at every point with one complement.
- [Submersion at a point](submersion-at-a-point.md) — the same normal form required at a single point.
- [Submersions at a point are closed under composition](comp-2.md) — for models without boundary.
- [Submersions are closed under composition](comp-4.md) — the same for submersions.
- [Submersions are open maps](is-open-map.md) — when the model of the source has no boundary.
- [Products of submersions](product-of-submersions.md)

## Sources

- Mathlib, [`Manifold.IsSubmersion`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Submersion.lean#L553 "Manifold.IsSubmersion").
- Mathlib, [`Manifold.IsSubmersionAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Submersion.lean#L171 "Manifold.IsSubmersionAt").
