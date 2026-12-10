# The tangent map of a map

Let $\mathbb{K}$ be a nontrivially normed field, and let $E$ and $E'$ be normed spaces over $\mathbb{K}$. Let $I$ be a model with corners on $E$ with model space $H$, and $I'$ a model with corners on $E'$ with model space $H'$. Let $M$ and $M'$ be topological spaces with atlases of charts to $H$ and $H'$; no smoothness of the transition maps is assumed.

For a map $f:M\to M'$, the tangent map of $f$ is the map between tangent bundles $TM\to TM'$ sending a tangent vector $v\in T_xM$ to the vector $df_x(v)\in T_{f(x)}M'$ at $f(x)$, where $df_x$ is the derivative of $f$ at $x$. At a point where $f$ is not differentiable, $df_x=0$, so every vector at $x$ goes to the zero vector at $f(x)$.

## Sources

- Mathlib, [`tangentMap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/MFDeriv/Defs.lean#L352 "tangentMap").
