# Continuity of an affine map and its linear part

Let $P,Q$ be topological additive torsors over modules $V,W$ over the same ring: each nonempty point space carries a free transitive translation action, and translation and the vector difference of two points are jointly continuous in the given topologies. An affine map $f:P\to Q$ is continuous if and only if its linear part $V\to W$ is continuous.

## Idea

Choosing a reference point identifies each point space homeomorphically with its translation vectors. These coordinate changes turn the affine map into its linear part, and changing the reference point only changes the coordinates.

## Statements

- [Testing an affine map through its linear part (`AffineMap.continuous_linear_iff`)](testing-an-affine-map-through-its-linear-part.md)

## In Mathlib

- [Inclusion of a nonempty affine subspace as a continuous affine map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/AffineSubspace.lean#L31 "AffineSubspace.subtypeA")
