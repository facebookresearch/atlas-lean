# Clopen sets

In a topological space $X$, a subset $S$ is clopen when it is both closed and open in $X$.

## Idea

The empty set and the whole space are always clopen. A nontrivial clopen subset splits a space into two disjoint open pieces: the subset and its complement.

## Statements

- [Clopen subsets of a topological space (`IsClopen`)](clopen-subsets-of-a-topological-space.md)

## In Mathlib

- [A subset is clopen exactly when its boundary is empty](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Clopen.lean#L35 "isClopen_iff_frontier_eq_empty")
- [A clopen subset of a product of two compact spaces is a finite union of products of clopen sets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/ClopenBox.lean#L58 "TopologicalSpace.Clopens.exists_finset_eq_sup_prod")
