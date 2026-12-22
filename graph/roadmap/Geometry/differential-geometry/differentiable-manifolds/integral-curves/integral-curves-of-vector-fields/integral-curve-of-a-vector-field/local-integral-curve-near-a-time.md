# Local integral curve near a time

Let $E$ be a real normed space, $I$ a model with corners on $E$ with model space $H$, and $M$ a topological space with an atlas of charts to $H$. No manifold, Hausdorff or completeness assumption is made. Let $v$ be a vector field on $M$: any choice of a tangent vector $v(x)\in T_xM$ for each $x\in M$, with no regularity required.

Let $t_0\in\mathbb{R}$. A map $\gamma:\mathbb{R}\to M$ is a local integral curve of $v$ at $t_0$ when there is a neighbourhood $U$ of $t_0$ in $\mathbb{R}$ such that, for every $t\in U$, $\gamma$ has at $t$ the manifold derivative $r\mapsto r\,v(\gamma(t))$ from $\mathbb{R}$ to $T_{\gamma(t)}M$, that is, $\gamma$ is differentiable at $t$ with velocity $\gamma'(t)=v(\gamma(t))$.

## Sources

- Mathlib, [`IsMIntegralCurveAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IntegralCurve/Basic.lean#L71 "IsMIntegralCurveAt").
