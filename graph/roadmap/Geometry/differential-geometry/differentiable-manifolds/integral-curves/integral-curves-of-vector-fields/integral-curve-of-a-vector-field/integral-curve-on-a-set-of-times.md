# Integral curve on a set of times

Let $E$ be a real normed space, $I$ a model with corners on $E$ with model space $H$, and $M$ a topological space with an atlas of charts to $H$. No manifold, Hausdorff or completeness assumption is made. Let $v$ be a vector field on $M$: any choice of a tangent vector $v(x)\in T_xM$ for each $x\in M$, with no regularity required.

Let $s\subseteq\mathbb{R}$ be any set. A map $\gamma:\mathbb{R}\to M$ is an integral curve of $v$ on $s$ when, for every $t\in s$, $\gamma$ has at $t$, within $s$, the manifold derivative $r\mapsto r\,v(\gamma(t))$ from $\mathbb{R}$ to $T_{\gamma(t)}M$. In other words, $\gamma$ is differentiable at $t$ relative to $s$ (in particular continuous at $t$ relative to $s$) with velocity $v(\gamma(t))$. Only the values of $\gamma$ on $s$ enter this condition.

## Sources

- Mathlib, [`IsMIntegralCurveOn`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IntegralCurve/Basic.lean#L65 "IsMIntegralCurveOn").
