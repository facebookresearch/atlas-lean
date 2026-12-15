# Uniqueness of global integral curves

Let $E$ be a real normed space, $I$ a model with corners on $E$ with model space $H$, and $M$ a Hausdorff $C^1$ manifold modelled on $I$. Let $v$ be a vector field on $M$ whose section $x\mapsto(x,v(x))$ of the tangent bundle is $C^1$ on all of $M$. Let $\gamma,\gamma':\mathbb{R}\to M$ be global integral curves of $v$, and assume that $\gamma(t)$ is an interior point of $M$ for every $t\in\mathbb{R}$ (this is assumed for $\gamma$ only). If $\gamma(t_0)=\gamma'(t_0)$ for some $t_0\in\mathbb{R}$, then $\gamma=\gamma'$.

## Sources

- Mathlib, [`isMIntegralCurve_eq_of_contMDiff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IntegralCurve/ExistUnique.lean#L240 "isMIntegralCurve_eq_of_contMDiff").
