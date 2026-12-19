# Pointwise actions on finite subsets

Let $M$ be a monoid acting on a set $X$, with decidable equality on both $M$ and $X$. The finite subsets of $M$ form a monoid under pairwise products, with identity $\{1\}$, and act on finite subsets of $X$. For finite subsets $A\subseteq M$ and $S\subseteq X$, the image of $S$ under $A$ consists of all $a\cdot x$ with $a\in A$ and $x\in S$, without repetitions. This action includes empty subsets.

## Idea

Let the integers act on themselves by multiplication, and take $A=\{-1,1\}$ and $S=\{-2,2\}$. Multiplying by $1$ fixes both points of $S$; multiplying by $-1$ swaps them. Thus $A\cdot S=S$ has just two elements, although the bound $|A|\,|S|$ counts four input pairs.

Source: Mathlib, [`Finset.mulAction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Action/Pointwise/Finset.lean#L85 "Finset.mulAction").

## Statements

- [Action by finite sets of scalars](finite-subset-action.md)
- [Size bound for a finite pointwise image](size-estimate.md) — bounds the number of outputs using the pairs that produce them, without assuming the scalars form a monoid.

## In Mathlib

- [Scalar images of finite subsets for zero-preserving maps](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Action/Pointwise/Finset.lean#L36 "Finset.smulZeroClass")
