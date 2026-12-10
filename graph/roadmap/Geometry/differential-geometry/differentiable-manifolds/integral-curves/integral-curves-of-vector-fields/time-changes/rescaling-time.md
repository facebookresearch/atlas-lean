# Rescaling time multiplies the vector field

Let $M$ be a topological space with charts in $H$, where $H$ has a model with corners in a real normed space $E$. Let $v$ assign to each $x\in M$ a vector $v(x)\in T_xM$. Suppose $\gamma:\mathbb R\to M$ is an integral curve on a set $S\subseteq\mathbb R$: for each $u\in S$, it has $h\mapsto h\,v(\gamma(u))$ as a manifold derivative within $S$ at $u$.

For any $a\in\mathbb R$, put $\eta(t)=\gamma(at)$ and $A=\{t\in\mathbb R:at\in S\}$. Then $\eta$ is an integral curve of the field $x\mapsto a\,v(x)$ on $A$: at each $t\in A$ it has manifold derivative $h\mapsto h\,a\,v(\eta(t))$ within $A$. This includes $a=0$ and does not require $S$ to be nonempty or open.

Source: Mathlib, [`IsMIntegralCurveOn.comp_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IntegralCurve/Transform.lean#L105 "IsMIntegralCurveOn.comp_mul").
