# Dependent sums of subsets

Let $I$ be an index type and let $A_i$ be a type for each $i\in I$. Given a subset $S\subseteq I$ and subsets $T_i\subseteq A_i$, their dependent sum consists of the pairs $(i,x)$ such that $i\in S$ and $x\in T_i$.

## Idea

Unlike a Cartesian product, the type in which the second entry lives depends on the first.

## Statements

- [Definition of dependent sums of subsets (`Set.sigma`)](definition-of-dependent-sums-of-subsets.md).

## In Mathlib

- [Equivalence with the dependent pairs of elements of the component subsets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Equiv/Sigma.lean#L24 "Equiv.Set.sigma").
