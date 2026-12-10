# The vector-valued differential within a set

Let $K$ be a nontrivially normed field, $E$ a normed $K$-space, and $M$ a topological space charted on a topological space $H$ with model with corners $I:H\to E$. Give a normed $K$-space $V$ its identity charts and model with corners. For $f:M\to V$ and $S\subseteq M$, the differential within $S$ assigns to every $x\in M$ a continuous $K$-linear map $T_xM\to V$. It is the manifold derivative at $x$ within $S$, followed by the canonical identification $T_{f(x)}V\to V$. No membership $x\in S$ is required; if $f$ is not differentiable at $x$ within $S$, the manifold derivative there is zero.

Source: Mathlib, [`mvfderivWithin`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/MFDeriv/NormedSpace.lean#L579 "mvfderivWithin").
