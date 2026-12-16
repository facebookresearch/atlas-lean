# A global integral curve is periodic or injective

Let $E$ be a real normed space, $I$ a model with corners on $E$ with model space $H$, and $M$ a Hausdorff $C^1$ manifold modelled on $I$ without boundary (every point of $M$ is an interior point). Let $v$ be a vector field on $M$ whose section $x\mapsto(x,v(x))$ of the tangent bundle is $C^1$ on all of $M$, and let $\gamma:\mathbb{R}\to M$ be a global integral curve of $v$. Then exactly one of the following holds:

1. $\gamma$ is periodic with a positive period: there is $T>0$ with $\gamma(t+T)=\gamma(t)$ for all $t\in\mathbb{R}$;
2. $\gamma$ is injective.

## Sources

- Mathlib, [`IsMIntegralCurve.periodic_xor_injective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IntegralCurve/ExistUnique.lean#L270 "IsMIntegralCurve.periodic_xor_injective").
