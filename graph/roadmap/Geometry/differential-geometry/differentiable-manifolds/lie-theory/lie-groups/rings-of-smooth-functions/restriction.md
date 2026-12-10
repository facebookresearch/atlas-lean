# Restriction to an open subset

Let $n$ be a nonnegative integer, $\infty$ (smooth), or $\omega$ (analytic).
Let $N$ and $R$ be topological spaces with charts modelled on $I$ and $J$,
respectively, both models with corners in normed spaces over the same
nontrivially normed field $k$. Suppose $R$ is a ring and its charts make it a
$C^n$ manifold with jointly $C^n$ addition and multiplication.

For open subsets $U\subseteq V$ of $N$, with their induced charts, restriction
is a ring homomorphism between the pointwise rings of $C^n$ functions:

$$
C^n(V,R)\longrightarrow C^n(U,R),\qquad f\longmapsto f|_U.
$$

Source: Mathlib, [`ContMDiffMap.restrictRingHom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Algebra/SmoothFunctions.lean#L205 "ContMDiffMap.restrictRingHom").
