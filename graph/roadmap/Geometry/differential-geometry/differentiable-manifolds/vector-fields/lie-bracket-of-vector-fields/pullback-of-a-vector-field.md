# Pullback of a vector field

Let $\mathbb{K}$ be a nontrivially normed field, and let $E$ and $E'$ be normed spaces over $\mathbb{K}$. Let $I$ be a model with corners on $E$ with model space $H$, and $I'$ a model with corners on $E'$ with model space $H'$. Let $M$ and $M'$ be topological spaces with atlases of charts to $H$ and $H'$; no smoothness of the transition maps is assumed.

For a map $f:M\to M'$ and a vector field $V$ on $M'$ (any choice of $V(y)\in T_yM'$ for each $y$), the pullback $f^*V$ is the vector field on $M$ given at $x\in M$ by

$$
(f^*V)(x)=(df_x)^{-1}\,V(f(x))
$$

when the derivative $df_x:T_xM\to T_{f(x)}M'$ has a continuous linear inverse, and by $(f^*V)(x)=0$ otherwise.

## Sources

- Mathlib, [`VectorField.mpullback`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorField/Pullback.lean#L106 "VectorField.mpullback").
