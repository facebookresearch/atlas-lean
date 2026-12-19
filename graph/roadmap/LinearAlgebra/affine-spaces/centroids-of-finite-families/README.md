# Centroids of finite families

For an affine space over a division ring, the centroid of the points indexed by a finite set $S$ is their affine combination with the same weight $(\#S)^{-1}$ on every index, where $\#S$ is the cardinality of $S$ cast into the division ring. The convention is $0^{-1}=0$: if this cast vanishes, even for a nonempty set in positive characteristic, every weight is zero.

## Idea

When the cardinality is nonzero in the ring these weights sum to one. Treating the input as an indexed family allows repeated points to count more than once.

## Statements

- [Equal weights for a centroid](equal-weights-for-a-centroid.md) (`Finset.centroid`)

## In Mathlib

- [`Affine.Simplex.centroid`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/AffineSpace/Simplex/Centroid.lean#L59 "Affine.Simplex.centroid"): the centroid formed from all vertices of a simplex.
