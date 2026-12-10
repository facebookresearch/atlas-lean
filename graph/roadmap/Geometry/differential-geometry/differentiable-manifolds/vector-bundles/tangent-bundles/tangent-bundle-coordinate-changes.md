# Coordinate changes of the tangent bundle

Let $k$ be a nontrivially normed field, $E$ a normed $k$-space, $I$ a model with corners on $E$ with model space $H$, and $M$ a $C^1$ manifold modelled on $I$. The tangent bundle core of $M$ is the following vector bundle core over $M$ with fibre $E$, indexed by the charts $\varphi$ in the atlas of $M$:

- the base set of $\varphi$ is its domain;
- the index assigned to $x\in M$ is the preferred chart at $x$;
- the coordinate change from $\varphi_i$ to $\varphi_j$ at $x\in M$ is the continuous linear map $E\to E$ given by the derivative of $I\circ\varphi_j\circ\varphi_i^{-1}\circ I^{-1}$ at the point $I(\varphi_i(x))$, taken within the range of $I$.

As a vector bundle core requires, these coordinate changes are the identity when $i=j$ on the base set, and they depend continuously on $x$ on $\mathrm{dom}\,\varphi_i\cap\mathrm{dom}\,\varphi_j$. They also satisfy the cocycle condition on triple overlaps.

## Sources

- Mathlib, [`tangentBundleCore`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/Tangent.lean#L88 "tangentBundleCore").
