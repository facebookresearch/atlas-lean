# Riemannian extended distance

Let $E$ be a real normed space, $I$ a model with corners on $E$ with model space $H$, and $M$ a topological space with an atlas of charts to $H$. Suppose each tangent space $T_xM$ carries an extended norm $\lVert\cdot\rVert_e$, with values in $[0,\infty]$; no other condition is imposed on these norms.

The Riemannian extended distance between $x,y\in M$ is

$$
d(x,y)=\inf_{\gamma}\int_{[0,1]}\lVert\gamma'(t)\rVert_e\,dt\in[0,\infty],
$$

where $\gamma$ ranges over the continuous paths $\gamma:[0,1]\to M$ with $\gamma(0)=x$ and $\gamma(1)=y$ that are $C^1$ as maps from the manifold with boundary $[0,1]$ to $M$, the integral is the lower Lebesgue integral for Lebesgue measure, and $\gamma'(t)\in T_{\gamma(t)}M$ is the derivative of $\gamma$ at $t$ (one-sided at the endpoints) applied to the unit tangent vector $1$ of $[0,1]$. When there is no such path, the infimum is $\infty$.

## Sources

- Mathlib, [`Manifold.riemannianEDist`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Riemannian/PathELength.lean#L208 "Manifold.riemannianEDist").
