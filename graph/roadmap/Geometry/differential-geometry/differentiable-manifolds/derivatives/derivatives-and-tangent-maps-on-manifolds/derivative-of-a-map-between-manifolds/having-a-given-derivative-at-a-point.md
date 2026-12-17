# Having a given derivative at a point

Let $\mathbb{K}$ be a nontrivially normed field, and let $E$ and $E'$ be normed spaces over $\mathbb{K}$. Let $I$ be a model with corners on $E$ with model space $H$, and $I'$ a model with corners on $E'$ with model space $H'$. Let $M$ and $M'$ be topological spaces with atlases of charts to $H$ and $H'$; no smoothness of the transition maps is assumed.

Let $f:M\to M'$, let $x\in M$, and let $L:T_xM\to T_{f(x)}M'$ be a continuous $\mathbb{K}$-linear map, where $T_xM$ is a copy of $E$ and $T_{f(x)}M'$ a copy of $E'$. Let $\varphi$ be the extended chart of $M$ at $x$ (the preferred chart followed by $I$) and $\psi$ the extended chart of $M'$ at $f(x)$. Then $f$ has derivative $L$ at $x$ when:

1. $f$ is continuous at $x$, and
2. $\psi\circ f\circ\varphi^{-1}:E\to E'$ has Fréchet derivative $L$, viewed as a linear map $E\to E'$, at the point $\varphi(x)$ within the range of $I$.

## Sources

- Mathlib, [`HasMFDerivAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/MFDeriv/Defs.lean#L314 "HasMFDerivAt").
