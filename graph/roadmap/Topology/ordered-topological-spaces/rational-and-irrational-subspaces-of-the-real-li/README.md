# Rational and irrational subspaces of the real line

If $K$ is a compact subset of $\mathbb Q$ with its usual subspace topology from $\mathbb R$, then its interior in $\mathbb Q$ is empty.

## Idea

The image of $K$ is compact and hence closed in the real line. If it contained all rationals in a nonempty open interval, it would contain their irrational limit points as well.

## Statements

- [Compact subsets of the rationals have empty interior (`Rat.interior_compact_eq_empty`)](compact-subsets-of-the-rationals-have-empty-inte.md)

## In Mathlib

- [The irrational numbers form a dense subset of the real line](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Instances/Irrational.lean#L48 "dense_irrational")
- [The inclusion of the rationals into the reals is a dense embedding](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Instances/Rat.lean#L46 "Rat.isDenseEmbedding_coe_real")
