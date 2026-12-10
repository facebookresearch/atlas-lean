# Pairing Cⁿ maps into the same fibres

Let $B$ be a charted space with a model with corners on a real normed space. Let $V\to B$ be a topological real vector bundle with normed model fibre $F$, each fibre $V_x$ carrying a real inner product inducing its norm. Fix $n\in\mathbb N\cup\{\infty,\omega\}$, where $C^\infty$ means smooth and $C^\omega$ analytic. Suppose the given inner products form a $C^n$ section of the bundle of continuous bilinear forms.

Let $M$ be a charted space with a model with corners on a real normed space and let $b:M\to B$. Choose $v_m,w_m\in V_{b(m)}$ for each $m\in M$. If both maps $m\mapsto(b(m),v_m)$ and $m\mapsto(b(m),w_m)$ into the total space are $C^n$, then $m\mapsto\langle v_m,w_m\rangle_{b(m)}$ is a $C^n$ real-valued function on $M$.

Regularity is tested in the preferred extended charts at each point and its image: the map must be continuous there, and its coordinate expression must be $C^n$ within the source model's range. On a bundle total space, the chart uses the preferred trivialization and base chart at the base point.

Source: Mathlib, [`ContMDiff.inner_bundle`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/Riemannian.lean#L158 "ContMDiff.inner_bundle").
