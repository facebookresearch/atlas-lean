# Covering and inductive dimension

For a topological space $X$, small inductive dimension less than $0$ means that $X$ is empty. For a natural number $n$, dimension less than $n+1$ means that $X$ has a topological basis such that the boundary of every member, with its subspace topology, has small inductive dimension less than $n$.

## Idea

At the first step all those boundaries must be empty: a basis of clopen sets suffices. The next step allows nonempty boundaries, provided they already satisfy that first bound. This measures dimension differently from counting overlaps in open covers.

## Statements

- [A recursive bound on small inductive dimension (`HasSmallInductiveDimensionLT`)](inductive-dimension-by-boundaries.md)
- [Covering dimension at most n](cover-le.md) — Gives the open-cover bound to compare with the recursive boundary condition.
- [Small inductive and covering dimension can differ for compact Hausdorff spaces](scottish-book187b-refuted.md) — Shows why one cannot identify the two bounds for all compact Hausdorff spaces.
- [Erdős Problem 909](square-of-equal-dimension.md) — Asks how small inductive dimension behaves when a separable metric space is squared.
- [A separable metric space whose square has the same dimension](square-of-equal-dimension-holds.md) — Gives examples in which passing to the square preserves the prescribed dimension.

## In Mathlib

- [The numerical dimension obtained from the inductive bounds](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/InductiveDimension/Functions.lean#L32 "smallInductiveDimension")
