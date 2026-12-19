# Centroids of finite families

For points of an affine space over a division ring indexed by a finite set $S$, let $n$ be the cardinality of $S$ cast into that ring. If $n$ is nonzero, the centroid is their affine combination with equal weights $n^{-1}$. If $n=0$, Mathlib uses $0^{-1}=0$: all weights are zero, so the weighted displacement vanishes and the construction returns its chosen base point in the ambient affine space. This fallback is not a combination with weights summing to one; it applies to the empty set and can also occur for a nonempty set in positive characteristic.

## Idea

When the cardinality is nonzero in the ring these weights sum to one. Treating the input as an indexed family allows repeated points to count more than once.

## Statements

- [Equal weights for a centroid](equal-weights-for-a-centroid.md) (`Finset.centroid`)

## In Mathlib

- [`Affine.Simplex.centroid`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/AffineSpace/Simplex/Centroid.lean#L59 "Affine.Simplex.centroid"): the centroid formed from all vertices of a simplex.
