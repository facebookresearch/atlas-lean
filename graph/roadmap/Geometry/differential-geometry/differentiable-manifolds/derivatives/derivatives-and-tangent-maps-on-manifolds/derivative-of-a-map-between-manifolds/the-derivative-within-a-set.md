# The derivative within a set

Let $\mathbb{K}$ be a nontrivially normed field, and let $E$ and $E'$ be normed spaces over $\mathbb{K}$. Let $I$ be a model with corners on $E$ with model space $H$, and $I'$ a model with corners on $E'$ with model space $H'$. Let $M$ and $M'$ be topological spaces with atlases of charts to $H$ and $H'$; no smoothness of the transition maps is assumed.

For a map $f:M\to M'$, a set $s\subseteq M$ and a point $x\in M$, the derivative of $f$ at $x$ within $s$ is a continuous $\mathbb{K}$-linear map $T_xM\to T_{f(x)}M'$, where $T_xM$ is a copy of $E$ and $T_{f(x)}M'$ a copy of $E'$. Let $\varphi$ be the extended chart of $M$ at $x$ (the preferred chart followed by $I$) and $\psi$ the extended chart of $M'$ at $f(x)$, and let $A=\{y\in\operatorname{range}I:\varphi^{-1}(y)\in s\}$.

- If $f$ is differentiable within $s$ at $x$, that is, $f$ is continuous at $x$ within $s$ and $\psi\circ f\circ\varphi^{-1}$ is Fréchet differentiable at $\varphi(x)$ within $A$, then the derivative is the Fréchet derivative of $\psi\circ f\circ\varphi^{-1}$ at $\varphi(x)$ within $A$.
- Otherwise it is $0$.

The point $x$ need not belong to $s$.

## Sources

- Mathlib, [`mfderivWithin`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/MFDeriv/Defs.lean#L325 "mfderivWithin").
