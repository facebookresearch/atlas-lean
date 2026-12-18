# The derivative of a map at a point

Let $\mathbb{K}$ be a nontrivially normed field, and let $E$ and $E'$ be normed spaces over $\mathbb{K}$. Let $I$ be a model with corners on $E$ with model space $H$, and $I'$ a model with corners on $E'$ with model space $H'$. Let $M$ and $M'$ be topological spaces with atlases of charts to $H$ and $H'$; no smoothness of the transition maps is assumed. Every tangent space $T_xM$ is a copy of $E$, and every $T_yM'$ a copy of $E'$.

For a map $f:M\to M'$ and a point $x\in M$, the derivative of $f$ at $x$ is a continuous $\mathbb{K}$-linear map $df_x:T_xM\to T_{f(x)}M'$, defined as follows. Let $\varphi$ be the extended chart of $M$ at $x$ (the preferred chart at $x$ followed by $I$, with values in $E$) and $\psi$ the extended chart of $M'$ at $f(x)$.

- If $f$ is differentiable at $x$ (continuous at $x$, and differentiable when read in these charts), then $df_x$ is the Fréchet derivative of $\psi\circ f\circ\varphi^{-1}:E\to E'$ at the point $\varphi(x)$, taken within the range of $I$.
- Otherwise $df_x=0$.

## Sources

- Mathlib, [`mfderiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/MFDeriv/Defs.lean#L336 "mfderiv").
