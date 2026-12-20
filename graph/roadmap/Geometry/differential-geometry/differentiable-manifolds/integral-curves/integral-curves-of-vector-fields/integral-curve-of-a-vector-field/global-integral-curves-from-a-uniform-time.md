# Global integral curves from a uniform existence time

Let $E$ be a real normed space, $I$ a model with corners on $E$ with model space $H$, and $M$ a Hausdorff $C^1$ manifold modelled on $I$ without boundary (every point of $M$ is an interior point). Let $v$ be a vector field on $M$ whose section $x\mapsto(x,v(x))$ of the tangent bundle is $C^1$ on all of $M$. Suppose there is $\varepsilon>0$ such that every $x\in M$ has a map $\gamma:\mathbb{R}\to M$ with $\gamma(0)=x$ that is an integral curve of $v$ on the open interval $(-\varepsilon,\varepsilon)$. Then every $x\in M$ has a global integral curve $\gamma:\mathbb{R}\to M$ of $v$ with $\gamma(0)=x$.

## Sources

- Mathlib, [`exists_isMIntegralCurve_of_isMIntegralCurveOn`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IntegralCurve/UniformTime.lean#L168 "exists_isMIntegralCurve_of_isMIntegralCurveOn").
