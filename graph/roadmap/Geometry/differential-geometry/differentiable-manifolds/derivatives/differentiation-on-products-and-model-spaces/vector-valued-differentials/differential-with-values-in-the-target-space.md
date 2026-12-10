# The differential with values in the target space

Let $K$ be a nontrivially normed field, $E$ a normed $K$-space, and $M$ a topological space charted on a topological space $H$ with model with corners $I:H\to E$. Give a normed $K$-space $V$ its identity charts and model with corners. For any $f:M\to V$ and $x\in M$, the vector-valued differential $df_x:T_xM\to V$ is the manifold derivative $T_xM\to T_{f(x)}V$ followed by the canonical continuous $K$-linear identification $T_{f(x)}V\to V$. This defines a continuous $K$-linear map at every point; the manifold derivative is taken to be zero where $f$ is not differentiable.

Source: Mathlib, [`mvfderiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/MFDeriv/NormedSpace.lean#L592 "mvfderiv").
