# Centroids of finite families

For an affine space over a division ring, the centroid of the points indexed by a finite set $S$ is their affine combination with the same weight $(\#S)^{-1}$ on every index, with the cardinality interpreted in the ring.

## Idea

When the cardinality is nonzero in the ring these weights sum to one. Treating the input as an indexed family allows repeated points to count more than once.

## Statements

- [Equal weights for a centroid](equal-weights-for-a-centroid.md) (`Finset.centroid`)

## In Mathlib

- [The centroid formed from all vertices of a simplex (`Affine.Simplex.centroid`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/AffineSpace/Simplex/Centroid.lean#L59 "Affine.Simplex.centroid").
