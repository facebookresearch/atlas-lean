# Composition preserves split differentials

Let $M,N,P$ be charted topological spaces with models with corners in normed vector spaces over a nontrivially normed field $K$. Take maps $f:M\to N$ and $g:N\to P$ and a point $x\in M$. Write $d$ for the manifold differential, with value zero at a point of nondifferentiability.

If $df_x$ and $dg_{f(x)}$ each have a continuous $K$-linear left inverse, then so does $d(g\circ f)_x$. Here a left inverse is defined on the whole target tangent space and its composite with the differential is the identity on the source tangent space.

Source: Mathlib, [`IsDiffImmersionAt.comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/ImmersionDiff.lean#L111 "IsDiffImmersionAt.comp").
