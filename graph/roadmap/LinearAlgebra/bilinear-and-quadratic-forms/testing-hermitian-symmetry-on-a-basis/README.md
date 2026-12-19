# Testing Hermitian symmetry on a basis

Let $R$ be a commutative semiring with a star operation (an involution on scalars acting as conjugation) and let $B$ be a sesquilinear form on an $R$-module, conjugate-linear in the first argument and linear in the second. For any basis $(b_i)$, conjugate symmetry of $B$ is equivalent to $B(b_j,b_i)$ being the star of $B(b_i,b_j)$ for every pair of basis indices.

## Idea

Checking the whole identity reduces to checking entries of the matrix of the form. Sesquilinearity extends it from basis pairs to arbitrary vectors.

## Statements

- [A basis-pair criterion for conjugate symmetry](a-basis-pair-criterion-for-conjugate-symmetry.md) (`LinearMap.isSymm_iff_basis`)

## In Mathlib

- [`LinearMap.IsRefl`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/SesquilinearForm/Basic.lean#L104 "LinearMap.IsRefl"): reflexivity of orthogonality for a sesquilinear pairing.
