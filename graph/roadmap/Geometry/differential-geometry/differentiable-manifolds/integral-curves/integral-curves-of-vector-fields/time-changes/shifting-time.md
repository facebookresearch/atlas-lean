# Shifting the time origin preserves the vector field

Let $M$ be a topological space charted in $H$, with a model with corners for $H$ in a real normed space $E$. Let $v(x)\in T_xM$ be a tangent vector for every $x\in M$. Given a map $\gamma:\mathbb R\to M$, a set $S\subseteq\mathbb R$ and a shift $b\in\mathbb R$, put $\eta(t)=\gamma(t+b)$ and $B=\{t\in\mathbb R:t+b\in S\}$.

Then $\eta$ is an integral curve of $v$ on $B$ if and only if $\gamma$ is an integral curve of $v$ on $S$. Here a curve $c$ is an integral curve of $v$ on a set $D$ when, at every $u\in D$, it has the manifold derivative $h\mapsto h\,v(c(u))$ within $D$. The statement holds for every set of times, including the empty set.

Source: Mathlib, [`isMIntegralCurveOn_comp_add`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IntegralCurve/Transform.lean#L50 "isMIntegralCurveOn_comp_add").
