# The differential of a sum

Let $K$ be a nontrivially normed field, $E$ a normed $K$-space, and $M$ a topological space charted on a topological space $H$ with model with corners $I:H\to E$. Give a normed $K$-space $V$ its identity charts and model with corners. Let $f,g:M\to V$ both be manifold differentiable at $x\in M$. Write $dh_x:T_xM\to V$ for the manifold derivative of a function $h:M\to V$ with its output identified as a vector in $V$. Then, as continuous $K$-linear maps,

$$
d(f+g)_x=df_x+dg_x.
$$

Source: Mathlib, [`mvfderiv_add`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/MFDeriv/NormedSpace.lean#L668 "mvfderiv_add").
