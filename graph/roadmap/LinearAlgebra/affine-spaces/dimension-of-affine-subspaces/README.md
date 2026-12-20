# Dimension of affine subspaces

For an affine subspace of a space over a ring, its dimension is a cardinal with an extra bottom value: the empty subspace has bottom dimension, and a nonempty subspace has dimension equal to the module rank of its direction.

## Idea

The extra value separates an empty space from one consisting of a single point, which has no nonzero directions.

## Statements

- [Rank of the translation directions](rank-of-the-translation-directions.md) (`AffineSubspace.dim`)

## In Mathlib

- [`finiteDimensional_direction_affineSpan_of_finite`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/AffineSpace/FiniteDimensional.lean#L71 "finiteDimensional_direction_affineSpan_of_finite"): over a division ring, the direction of the affine span of a finite set of points is finite-dimensional.
