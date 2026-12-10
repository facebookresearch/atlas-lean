# A left inverse for the differential at a point

Let $K$ be a nontrivially normed field. Let $M$ and $N$ be charted topological spaces with models with corners in normed $K$-vector spaces. Fix a map $f:M\to N$ and a point $x\in M$. Write $df_x:T_xM\to T_{f(x)}N$ for the manifold differential, taken to be zero when $f$ is not differentiable at $x$.

The map $f$ is an immersion at $x$ in the sense of differentials if there is a continuous $K$-linear map $L:T_{f(x)}N\to T_xM$ such that $L(df_x(v))=v$ for every $v\in T_xM$.

Source: Mathlib, [`IsDiffImmersionAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/ImmersionDiff.lean#L64 "IsDiffImmersionAt").
