# Evaluation at a point

Let $n$ be a nonnegative integer, $\infty$ (smooth), or $\omega$ (analytic).
Let $N$ and $R$ be topological spaces with charts modelled on $I$ and $J$,
respectively, both models with corners in normed spaces over the same
nontrivially normed field $k$. Suppose $R$ is a commutative ring and its charts
make it a $C^n$ manifold with jointly $C^n$ addition and multiplication.

For every $x\in N$, evaluation is a ring homomorphism from the pointwise ring
of $C^n$ maps $N\to R$ to $R$:

$$
\operatorname{ev}_x : C^n(N,R) \longrightarrow R,\qquad f\longmapsto f(x).
$$

Source: Mathlib, [`ContMDiffMap.evalRingHom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Algebra/SmoothFunctions.lean#L221 "ContMDiffMap.evalRingHom").
