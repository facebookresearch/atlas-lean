# Pointwise actions on finite subsets

Let $M$ be a monoid acting on a set $X$, with decidable equality on both $M$ and $X$. The finite subsets of $M$ form a monoid under pairwise products, with identity $\{1\}$, and act on finite subsets of $X$. The image of $S$ under a finite scalar set $A$ consists of all $a\cdot x$ with $a\in A$ and $x\in S$, without repetitions. This action includes empty subsets.

## Idea

Many pairs of inputs may have the same image. The result records that point once, not once for each way it can be reached.

Source: Mathlib, [`Finset.mulAction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Action/Pointwise/Finset.lean#L85 "Finset.mulAction").

## Statements

- [Action by finite sets of scalars](finite-subset-action.md)
- [Size bound for a finite pointwise image](size-estimate.md) — bounds the number of outputs using the pairs that produce them, without assuming the scalars form a monoid.

## In Mathlib

- [Scalar images of finite subsets for zero-preserving maps](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Action/Pointwise/Finset.lean#L36 "Finset.smulZeroClass")
