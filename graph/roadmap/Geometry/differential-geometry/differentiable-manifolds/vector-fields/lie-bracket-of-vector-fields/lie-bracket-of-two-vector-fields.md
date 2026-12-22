# Lie bracket of two vector fields

Let $\mathbb{K}$ be a nontrivially normed field, $E$ a normed space over $\mathbb{K}$, $I$ a model with corners on $E$ with model space $H$, and $M$ a topological space with an atlas of charts to $H$; no smoothness of the transition maps is assumed. A vector field is here any map $V$ assigning to each $x\in M$ a vector $V(x)\in T_xM$, where $T_xM$ is a copy of $E$; no regularity is required.

Convention: for a continuous linear map $L$, write $L^{-1}$ for its inverse when $L$ has a continuous linear inverse, and $L^{-1}=0$ otherwise.

Let $V,W$ be vector fields and $x_0\in M$, let $\varphi$ be the extended chart of $M$ at $x_0$ (the preferred chart followed by $I$, with values in $E$), and let $R$ be the range of $I$.

1. Transport the fields to $E$: for $y\in E$, put $\widetilde V(y)=\big(d\varphi^{-1}_y\big)^{-1}V(\varphi^{-1}(y))$ and likewise $\widetilde W$, where $d\varphi^{-1}_y$ is the derivative of $\varphi^{-1}:E\to M$ at $y$ within $R$.
2. Take the Lie bracket in $E$ within $R$ at $z=\varphi(x_0)$: $u=D\widetilde W(z)\,\widetilde V(z)-D\widetilde V(z)\,\widetilde W(z)$, with Fréchet derivatives taken within $R$.
3. Bring it back: the Lie bracket $[V,W](x_0)\in T_{x_0}M$ is $\big(d\varphi_{x_0}\big)^{-1}u$, where $d\varphi_{x_0}$ is the derivative of $\varphi:M\to E$ at $x_0$.

## Sources

- Mathlib, [`VectorField.mlieBracket`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorField/LieBracket.lean#L69 "VectorField.mlieBracket").
