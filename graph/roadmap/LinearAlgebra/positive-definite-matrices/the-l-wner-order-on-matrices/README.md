# The Löwner order on matrices

For square matrices over real or complex scalars, $A≤B$ in the Löwner order (not the entrywise order) if and only if $B-A$ is positive semidefinite.

## Idea

This is not a comparison of individual entries. In finite dimensions it asks whether the difference is Hermitian and gives a nonnegative quadratic form in every direction.

## Statements

- [Comparing matrices by a positive semidefinite difference](comparing-matrices-by-a-positive-semidefinite-di.md) (`Matrix.le_iff`)

## In Mathlib

- [`Matrix.IsHermitian.posSemidef_iff_eigenvalues_nonneg`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Matrix/PosDef.lean#L33 "Matrix.IsHermitian.posSemidef_iff_eigenvalues_nonneg"): testing a Hermitian matrix for positive semidefiniteness by its eigenvalues.
