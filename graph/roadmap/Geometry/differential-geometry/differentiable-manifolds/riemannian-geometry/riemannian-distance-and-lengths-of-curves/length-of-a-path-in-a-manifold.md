# Length of a path in a manifold

Let $E$ be a real normed space, $I$ a model with corners on $E$ with model space $H$, and $M$ a topological space with an atlas of charts to $H$. Suppose each tangent space $T_xM$ carries an extended norm $\lVert\cdot\rVert_e$, with values in $[0,\infty]$; no other condition is imposed on these norms.

For a map $\gamma:\mathbb{R}\to M$ and $a,b\in\mathbb{R}$, the length of $\gamma$ between $a$ and $b$ is the lower Lebesgue integral

$$
L(\gamma,a,b)=\int_{[a,b]}\lVert D\gamma(t)(1)\rVert_e\,dt\in[0,\infty]
$$

with respect to Lebesgue measure on the closed interval $[a,b]$ (empty when $b<a$). Here $D\gamma(t)(1)\in T_{\gamma(t)}M$ is the manifold derivative of $\gamma$ at $t$ applied to $1$, the velocity of $\gamma$ at $t$; at a $t$ where $\gamma$ is not differentiable it is taken to be $0$.

## Sources

- Mathlib, [`Manifold.pathELength`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Riemannian/PathELength.lean#L66 "Manifold.pathELength").
