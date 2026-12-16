# Maximum modulus principle on complex manifolds

Let $E$ and $F$ be complex normed vector spaces, let $I$ be a model with corners on $E$ without boundary (its range is all of $E$), and let $M$ be a $C^1$ manifold over $\mathbb{C}$ modelled on $I$. If a map $f:M\to F$ is complex differentiable at every point near $c\in M$ and $\|f\|$ has a local maximum at $c$, then $\|f\|$ is constant on a neighbourhood of $c$. As a consequence, on a compact preconnected such manifold every function complex differentiable everywhere is constant.

## Idea

In a chart around $c$ the function becomes a holomorphic map on an open subset of a complex normed space, and the classical maximum modulus principle applies there: the modulus of a holomorphic function cannot have a strict bump. Globally, each connected piece of a compact manifold is open and closed, hence compact, so $\|f\|$ attains a maximum on it; the set where that maximum is attained is open (by the local statement) and closed, so $\|f\|$ is constant on the piece, and a short extra argument upgrades this to $f$ itself being constant.

This is a sharp difference from real smooth manifolds, which carry many nonconstant smooth functions (bump functions). For example, every holomorphic function on the Riemann sphere or on a complex torus is constant, which is why one studies meromorphic functions or sections of line bundles on compact complex manifolds instead.

## Statements

- [Local maximum modulus principle on a complex manifold](local-maximum-modulus-on-complex-manifolds.md) — the main statement.
- [Holomorphic functions on a compact connected complex manifold are constant](holomorphic-on-compact-connected-is-constant.md) — the global consequence on compact manifolds.

## Sources

- Mathlib, [`Complex.norm_eventually_eq_of_mdifferentiableAt_of_isLocalMax`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Complex.lean#L55 "Complex.norm_eventually_eq_of_mdifferentiableAt_of_isLocalMax").
- Mathlib, [`MDifferentiable.apply_eq_of_compactSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Complex.lean#L163 "MDifferentiable.apply_eq_of_compactSpace").
