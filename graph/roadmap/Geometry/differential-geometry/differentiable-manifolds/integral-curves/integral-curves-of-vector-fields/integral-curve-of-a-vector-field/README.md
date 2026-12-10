# Integral curve of a vector field

Let $M$ be a topological space with an atlas of charts, modelled by a model with corners $I$ on a real normed space $E$, and let $v$ be a vector field on $M$, that is, any choice of tangent vector $v(x)\in T_xM$ at each point. A curve $\gamma:\mathbb{R}\to M$ is a (global) integral curve of $v$ when, at every time $t\in\mathbb{R}$, $\gamma$ is differentiable with velocity $\gamma'(t)=v(\gamma(t))$. Two variants ask this only for the times in a set $s\subseteq\mathbb{R}$, with derivatives taken relative to $s$, or only for the times in some neighbourhood of a given time $t_0$. The definitions need no manifold, Hausdorff or completeness assumption and no regularity of $v$.

## Idea

Imagine an arrow at each point. The equation prescribes the velocity of the curve, not just its direction: at each time the curve must follow the arrow at its current point. A local integral curve obeys this rule near a specified time; a global one obeys it for all time.

## Statements

- [Global integral curve](global-integral-curve.md) — the main definition: the velocity equation at every time.
- [Integral curve on a set of times](integral-curve-on-a-set-of-times.md) — the velocity equation only for times in a given set.
- [Local integral curve near a time](local-integral-curve-near-a-time.md) — the velocity equation on some neighbourhood of a given time.
- [Local existence of integral curves](local-existence-of-integral-curves.md) — on a manifold modelled on a Banach space, a field that is $C^1$ at an interior point has a local integral curve through it.
- [Uniqueness of global integral curves](uniqueness-of-global-integral-curves.md) — on a Hausdorff manifold, two global integral curves of a $C^1$ field that meet at one time are equal, provided the first stays in the interior.
- [Global integral curves from a uniform existence time](global-integral-curves-from-a-uniform-time.md) — the uniform time lemma: local curves on a fixed interval give global ones.
- [A global integral curve is periodic or injective](integral-curve-periodic-or-injective.md) — the dichotomy for global integral curves.
- [Maximality of the domain](subset-maximal-mintegral-curve-domain.md) — the times of an integral curve through $p$ on an open interval around $0$ lie in the maximal domain.
- [Maximality of the curve](eq-on-maximal-mintegral-curve.md) — for a $C^1$ field on a Hausdorff manifold without boundary, such a curve agrees with the maximal integral curve.

## In Mathlib

- [Uniqueness near a time when two integral curves meet at an interior point](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IntegralCurve/ExistUnique.lean#L133 "isMIntegralCurveAt_eventuallyEq_of_contMDiffAt")
- [Uniqueness on an open interval when the first curve stays in the interior](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IntegralCurve/ExistUnique.lean#L190 "isMIntegralCurveOn_Ioo_eqOn_of_contMDiff")

## Sources

- Mathlib, [`Mathlib/Geometry/Manifold/IntegralCurve/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IntegralCurve/Basic.lean#L76 "IsMIntegralCurve").
- Mathlib, [`Mathlib/Geometry/Manifold/IntegralCurve/ExistUnique.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IntegralCurve/ExistUnique.lean#L66 "exists_isMIntegralCurveAt_of_contMDiffAt").
- Mathlib, [`Mathlib/Geometry/Manifold/IntegralCurve/UniformTime.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IntegralCurve/UniformTime.lean#L168 "exists_isMIntegralCurve_of_isMIntegralCurveOn").
