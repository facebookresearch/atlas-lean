# Nonsingularity detected by a nonzero determinant

Let $A$ be a square matrix over a commutative integral domain with a finite, decidable index type. Write $P$ and $N$ for the sums of the permutation products of its entries over even and odd permutations, respectively, without their signs. Call $A$ nonsingular if $aP+bN=bP+aN$ forces $a=b$ for all scalars $a,b$. This condition is equivalent to $\det A\ne 0$.

## Idea

Over an integral domain a nonzero determinant need not be a unit. The test is for nonsingularity, not necessarily for an inverse with entries in the original ring.

## Statements

- [A matrix criterion over an integral domain](a-matrix-criterion-over-an-integral-domain.md)

## In Mathlib

- [`Matrix.detp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/SemiringInverse.lean#L34 "Matrix.detp"): Separating the two permutation signs in a determinant over a semiring.
