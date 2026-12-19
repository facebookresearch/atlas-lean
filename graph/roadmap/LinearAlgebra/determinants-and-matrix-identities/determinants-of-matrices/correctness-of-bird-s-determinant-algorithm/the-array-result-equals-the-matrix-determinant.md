# The array result equals the matrix determinant

Let $A$ be the $n$-by-$n$ matrix obtained by reading an array of $n^2$ entries over a commutative ring in row-major order, with indices starting at zero. Bird’s algorithm sets $F_0=A$ and $F_{t+1}=\mu(F_t)A$. The matrix $\mu(F)$ is zero below the diagonal, agrees with $F$ above it, and has diagonal entry $-\sum_{j=k+1}^{n-1}F_{jj}$ in row $k$ (an empty sum is zero). For $n\geq1$ the algorithm returns $(-1)^{n-1}(F_{n-1})_{00}$; for $n=0$ it returns $1$. In either case the result is $\det A$.

Source: Mathlib, [`BirdDet.det_eq_birdDet`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Bird/Correctness.lean#L303 "BirdDet.det_eq_birdDet").
