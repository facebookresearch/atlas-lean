# A nonzero time rescaling is reversible

Let $M$ be a topological space charted in $H$, with a model with corners for $H$ in a real normed space $E$. Choose a vector $v(x)\in T_xM$ for each $x\in M$, a map $\gamma:\mathbb R\to M$, a set $S\subseteq\mathbb R$ and a nonzero real number $a$. Write $\eta(t)=\gamma(at)$ and $A=\{t\in\mathbb R:at\in S\}$.

The curve $\eta$ is an integral curve of the field $x\mapsto a\,v(x)$ on $A$ if and only if $\gamma$ is an integral curve of $v$ on $S$. On the first side, $\eta$ must have manifold derivative $h\mapsto h\,a\,v(\eta(t))$ within $A$ at each $t\in A$. On the second, $\gamma$ must have manifold derivative $h\mapsto h\,v(\gamma(u))$ within $S$ at each $u\in S$. No condition is imposed at times outside the corresponding set.

Source: Mathlib, [`isMIntegralCurveOn_comp_mul_ne_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IntegralCurve/Transform.lean#L117 "isMIntegralCurveOn_comp_mul_ne_zero").
