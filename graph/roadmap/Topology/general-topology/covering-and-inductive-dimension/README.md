# Covering and inductive dimension

Covering dimension measures how much overlap is needed in [refinements of open covers](cover-le.md). Small inductive dimension instead looks recursively at boundaries of neighbourhoods: a space has small inductive dimension at most $n$ when it has a basis of open sets whose boundaries have small inductive dimension at most $n-1$, and only the empty space has dimension $-1$ ([`HasSmallInductiveDimensionLE`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/InductiveDimension/Classes.lean#L63 "HasSmallInductiveDimensionLE")). The two need not agree, [even for compact Hausdorff spaces](scottish-book187b-refuted.md). [Krull dimension](../krull-dimension-of-topological-spaces/README.md) uses chains of irreducible closed sets instead of open covers or boundaries of neighbourhoods.

- [Covering dimension at most n](cover-le.md)
- [Small inductive and covering dimension can differ for compact Hausdorff spaces](scottish-book187b-refuted.md)
- [Erdős Problem 909](square-of-equal-dimension.md)
- [A separable metric space whose square has the same dimension](square-of-equal-dimension-holds.md)
