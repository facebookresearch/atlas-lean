# Testing smoothness of maps out of a closed interval

Let $a<b$ be real numbers and let $J=[a,b]$ have its usual half-line charts. Let $M$ be a topological space charted on a topological space $H$, with a model with corners from $H$ into a real normed vector space $E$. Write $p:\mathbb R\to J$ for the projection $p(t)=\max(a,\min(b,t))$.

For any $f:J\to M$ and any $r\in\mathbb N\cup\{\infty,\omega\}$, the composite $f\circ p:\mathbb R\to M$ is $C^r$ **on $[a,b]$**, using the usual real-line model, if and only if $f$ is $C^r$ as a map from the manifold with boundary $J$. The order $\omega$ means analytic.

Source: Mathlib, [the criterion using interval projection](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Instances/Icc.lean#L169 "contMDiffOn_comp_projIcc_iff").
