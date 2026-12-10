# Time shifts and rescalings of integral curves

Let $M$ be a topological space charted in a space $H$ with a model with corners in a real normed space $E$. Suppose $v$ assigns a tangent vector $v(x)\in T_xM$ to each $x\in M$. If $\gamma:\mathbb R\to M$ is an integral curve of $v$ on a set $S\subseteq\mathbb R$, then for any real $a$, the curve $t\mapsto\gamma(at)$ is an integral curve of $x\mapsto a\,v(x)$ on $\{t\in\mathbb R:at\in S\}$. In each case the velocity is taken within the indicated set of times.

## Idea

Shifting the clock changes when the curve visits a point, but not its velocity there. Changing the rate of the clock multiplies the velocity, so it multiplies the vector field as well.

## Statements

- [Rescaling time multiplies the vector field](rescaling-time.md) — includes a clock stopped at time zero.
- [A nonzero time rescaling is reversible](reversible-rescaling.md) — the integral-curve conditions are equivalent when the scale factor is nonzero.
- [Shifting the time origin preserves the vector field](shifting-time.md) — a translation changes only the set of times.

## Background

- [Integral curve of a vector field](../integral-curve-of-a-vector-field/README.md)

## In Mathlib

- [Shifting a local solution](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IntegralCurve/Transform.lean#L71 "isMIntegralCurveAt_comp_add")
- [Rescaling a local solution by a nonzero factor](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IntegralCurve/Transform.lean#L129 "isMIntegralCurveAt_comp_mul_ne_zero")
- [Shifting a global solution](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IntegralCurve/Transform.lean#L88 "isMIntegralCurve_comp_add")
- [Rescaling a global solution](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IntegralCurve/Transform.lean#L134 "IsMIntegralCurve.comp_mul")
