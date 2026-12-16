# Submersion

Let $\mathbb{K}$ be a nontrivially normed field, let $n\in\mathbb{N}\cup\{\infty,\omega\}$, and let $E$ and $E'$ be normed $\mathbb{K}$-vector spaces carrying models with corners $I$ on $E$ (with model space $H$) and $J$ on $E'$ (with model space $G$). Let $M$ and $N$ be topological spaces with atlases of charts with values in $H$ and in $G$ respectively. A map $f:M\to N$ is a $C^n$ submersion when, for one normed space $F$ chosen once for all points, around every $x\in M$ and $f(x)$ there are charts of the maximal $C^n$ atlases, the first mapped by $f$ into the second, in which $f$ reads $u\mapsto\mathrm{pr}_1(L(u))$ for some continuous linear isomorphism $L:E\to E'\times F$.

## Idea

A submersion is a map that, near each point, looks like the projection $\mathbb{R}^m\times\mathbb{R}^k\to\mathbb{R}^m$ onto the first factor. Typical examples are the projection of a product $M\times P\to M$ and the bundle projection of a vector bundle. Because of the normal form, the fibres of a submersion are locally like slices $\{a\}\times\mathbb{R}^k$, which is the reason regular level sets are submanifolds.

For finite-dimensional real manifolds without boundary and $n\ge1$, a $C^n$ map has this normal form at every point exactly when its differential $df_x$ is surjective at every point (by the inverse function theorem). Requiring the normal form directly also makes sense for manifolds modelled on infinite-dimensional spaces, where a complement $F$, playing the role of the kernel of the differential, has to be supplied. The pointwise notion fixes one point; the global notion asks for it at every point with a single $F$. Submersions compose when the models of the first two manifolds have no boundary, and they are open maps when the model of the source has no boundary.

## Statements

- [Submersions](submersion.md) — the main definition, at every point with one complement.
- [Submersion at a point](submersion-at-a-point.md) — the same normal form required at a single point.
- [Submersions at a point are closed under composition](comp-2.md) — for models without boundary.
- [Submersions are closed under composition](comp-4.md) — the same for submersions.
- [Submersions are open maps](is-open-map.md) — when the model of the source has no boundary.

## Sources

- Mathlib, [`Manifold.IsSubmersion`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Submersion.lean#L553 "Manifold.IsSubmersion").
- Mathlib, [`Manifold.IsSubmersionAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Submersion.lean#L171 "Manifold.IsSubmersionAt").
