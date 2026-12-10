# Injective differentials split for finite-dimensional targets

Let $K$ be a complete nontrivially normed field. Let $M$ and $N$ be charted topological spaces with models with corners in normed $K$-vector spaces, with the model vector space of $N$ finite-dimensional. For a map $f:M\to N$ and $x\in M$, use the manifold differential $df_x$ (zero if $f$ is not differentiable there).

If $df_x$ is injective, there is a continuous $K$-linear map $L:T_{f(x)}N\to T_xM$ satisfying $L(df_x(v))=v$ for every $v\in T_xM$.

Source: Mathlib, [`IsDiffImmersionAt.of_injective_of_finiteDimensional`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/ImmersionDiff.lean#L164 "IsDiffImmersionAt.of_injective_of_finiteDimensional").
