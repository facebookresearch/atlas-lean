# Local existence of integral curves

Let $E$ be a real Banach space (a complete real normed space), $I$ a model with corners on $E$ with model space $H$, and $M$ a $C^1$ manifold modelled on $I$. Let $v$ be a vector field on $M$, a choice of $v(x)\in T_xM$ for each $x\in M$. Let $t_0\in\mathbb{R}$ and $x_0\in M$, and assume:

1. the section $x\mapsto(x,v(x))$ of the tangent bundle $TM$ is $C^1$ at $x_0$;
2. $x_0$ is an interior point of $M$: its image under the extended chart at $x_0$ lies in the interior of the range of $I$.

Then there is a map $\gamma:\mathbb{R}\to M$ with $\gamma(t_0)=x_0$ that is a local integral curve of $v$ at $t_0$: on some neighbourhood of $t_0$, $\gamma$ is differentiable with $\gamma'(t)=v(\gamma(t))$.

## Sources

- Mathlib, [`exists_isMIntegralCurveAt_of_contMDiffAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IntegralCurve/ExistUnique.lean#L66 "exists_isMIntegralCurveAt_of_contMDiffAt").
