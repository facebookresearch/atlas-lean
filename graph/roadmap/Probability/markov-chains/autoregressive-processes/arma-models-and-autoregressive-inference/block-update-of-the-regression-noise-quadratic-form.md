# Block update of the regression noise quadratic form

Let $p,m\ge 1$ be integers. Let $N$ be a real symmetric positive definite
$p\times p$ matrix and $s\in\mathbb R^p$. Write $Q(N,s)=s^\top N^{-1}s$.
For a block of $m$ observations with design rows $X\in\mathbb R^{m\times p}$
and noise vector $e\in\mathbb R^m$, put

$$
N_+=N+X^\top X,\qquad s_+=s+X^\top e,\qquad
r=e-XN^{-1}s,\qquad H=I_m+XN^{-1}X^\top,
$$

where $I_m$ is the identity matrix. No rank condition is imposed on $X$.
Then $N_+$ and $H$ are positive definite and

$$
Q(N_+,s_+)-Q(N,s)=e^\top e-r^\top H^{-1}r.
$$

For one row $x^\top$ with noise $\varepsilon$, the increment is

$$
\varepsilon^2-\frac{(\varepsilon-x^\top N^{-1}s)^2}{1+x^\top N^{-1}x}.
$$

## Expansion

Positive definiteness of the two updated matrices and the block and
single-observation identities.

## Depends on

- [Inverse of a square matrix](../../../../LinearAlgebra/matrix-algebra/invertible-matrices/inv.md)
- [Positive definite matrix](../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md)

## Proof depends on

- [The inverse of a positive definite matrix is positive definite](../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def-inv.md)
- [Difference of matrix inverses over a commutative ring](../../../../LinearAlgebra/matrix-algebra/invertible-matrices/difference-of-matrix-inverses-over-a-commutative-ring.md)

## Sources

- The block identity and its single-observation case are derived here.
  The inverse difference identity is Mathlib's [`Matrix.inv_sub_inv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/NonsingularInverse.lean#L649-L652).
