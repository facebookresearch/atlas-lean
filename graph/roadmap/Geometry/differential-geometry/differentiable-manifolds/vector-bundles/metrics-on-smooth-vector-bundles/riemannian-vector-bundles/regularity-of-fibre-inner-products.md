# When fibre inner products vary Cⁿ

Let $B$ be a charted space with a model with corners on a real normed space. Let $V\to B$ be a topological real vector bundle with normed model fibre $F$, each fibre $V_x$ carrying a real inner product inducing its norm. Fix $n\in\mathbb N\cup\{\infty,\omega\}$, where $C^\infty$ means smooth and $C^\omega$ analytic.

The bundle is $C^n$ Riemannian if there exists a family $g_x:V_x\times V_x\to\mathbb R$ of continuous bilinear forms such that $x\mapsto(x,g_x)$ is a $C^n$ map into the total space of the bilinear-form bundle, and $g_x(v,w)=\langle v,w\rangle_x$ for every $x$ and all $v,w\in V_x$.

Regularity is tested in the preferred extended charts at each point and its image: the map must be continuous there, and its coordinate expression must be $C^n$ within the source model's range. On a bundle total space, the chart uses the preferred trivialization and base chart at the base point.

Source: Mathlib, [`IsContMDiffRiemannianBundle`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/Riemannian.lean#L68 "IsContMDiffRiemannianBundle").
