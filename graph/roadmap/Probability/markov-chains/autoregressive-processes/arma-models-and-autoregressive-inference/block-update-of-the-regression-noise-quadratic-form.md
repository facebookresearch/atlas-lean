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

## Depends on

- [Inverse of a square matrix](../../../../LinearAlgebra/matrix-algebra/invertible-matrices/inv.md)
- [Positive definite matrix](../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md)

## Proof depends on

- [The inverse of a positive definite matrix is positive definite](../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def-inv.md): $N^{-1}$ is positive definite.
- [Positive definite matrices are positive semidefinite](../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def-pos-semidef.md): for $N^{-1}$.
- Positive definite matrices are invertible, the identity is positive definite, and a positive definite plus a positive semidefinite matrix is positive definite (Mathlib, `Matrix.PosDef.isUnit`, `Matrix.PosDef.one`, `Matrix.PosDef.add_posSemidef`).
- $X^\top X$ is positive semidefinite, and so is $BAB^\top$ for positive semidefinite $A$ (Mathlib, `Matrix.posSemidef_conjTranspose_mul_self`, `Matrix.PosSemidef.mul_mul_conjTranspose_same`).
- [Woodbury identity for positive definite matrices](../../../../LinearAlgebra/matrix-decompositions/variational-data-assimilation-3d-var/woodbury.md): with $B=N^{-1}$, $R=I_m$ and design matrix $X$, using $(N^{-1})^{-1}=N$ and $I_m^{-1}=I_m$ (Mathlib, `Matrix.nonsing_inv_nonsing_inv`, `inv_one`).
- Matrix algebra used in the computation: over $\mathbb R$ the conjugate transpose is the transpose, the transpose of a product, distributivity and associativity of matrix-vector products, bilinearity and symmetry of the dot product, and inverse cancellation (Mathlib, `Matrix.conjTranspose_eq_transpose_of_trivial`, `Matrix.transpose_mul`, `Matrix.mulVec_add`, `Matrix.mulVec_sub`, `Matrix.mulVec_mulVec`, `Matrix.dotProduct_mulVec`, `dotProduct_add`, `dotProduct_sub`, `dotProduct_comm`, `Matrix.mul_nonsing_inv`, `Matrix.nonsing_inv_mul`); moving a transpose across a dot product (Mathlib, `Matrix.vecMul_transpose`), and invertibility through the determinant for the inverse-cancellation hypotheses (Mathlib, `Matrix.isUnit_iff_isUnit_det`).
- The inverse of a $1\times1$ matrix is the ring inverse of its entry (Mathlib, `Matrix.inv_subsingleton`), which over $\mathbb R$ is the reciprocal (Mathlib, `Ring.inverse_eq_inv`).
- The inverse of a symmetric invertible matrix is symmetric (plain text).

## Expansion

- Formalize the block update of the regression noise quadratic form.

## Sources

- The block identity and its single-observation case are derived here.
  The inverse difference identity is Mathlib's [`Matrix.inv_sub_inv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/NonsingularInverse.lean#L649-L652).
