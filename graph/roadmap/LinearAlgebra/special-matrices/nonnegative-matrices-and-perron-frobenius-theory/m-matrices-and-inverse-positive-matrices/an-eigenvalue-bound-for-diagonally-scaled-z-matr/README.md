# An eigenvalue bound for diagonally scaled Z-matrices

Let $A$ be a finite square matrix on a decidable index type over a linearly ordered commutative ring with strict order compatibility and trivial star (conjugation fixes every scalar). Suppose $\operatorname{diag}(d)A$ is symmetric and positive definite, where the diagonal entries $d_i$ are all strictly positive. If the diagonal entries of $A$ are at most $m$ and it is a Z-matrix, meaning its off-diagonal entries are nonpositive, then any eigenvalue of the corresponding linear endomorphism is strictly less than $2m$.

## Idea

Let $v$ be a nonzero eigenvector with eigenvalue $\rho$, and let $u$ be the vector of absolute values of its entries. With $I$ the identity matrix, $N=mI-A$ has nonnegative entries, so the triangle inequality gives $Nu\geq |m-\rho|u$ coordinate by coordinate. The diagonal entries of $A$ are positive, so $m>0$. If $\rho\geq 2m$, this forces $Nu\geq mu$, or $Au\leq 0$ entrywise. Since every $d_i$ is positive and $u$ is nonnegative, the quadratic form of $\operatorname{diag}(d)A$ at the nonzero vector $u$ would be nonpositive, a contradiction.

## Statements

- [A strict upper bound from a positive definite scaling](a-strict-upper-bound-from-a-positive-definite-sc.md) (`Matrix.lt_two_mul_of_mul_diagonal_posDef_of_for_le_of_hasEigen`)
