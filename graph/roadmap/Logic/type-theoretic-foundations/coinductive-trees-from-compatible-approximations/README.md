# Coinductive trees from compatible approximations

Let $F$ be a polynomial specified by a type of shapes and a type of child positions for each shape. An element of its M-type consists of a tree approximation for each natural depth $n$, together with agreement between the approximations at depths $n$ and $n+1$. At depth zero nothing is exposed. At successor depth an approximation gives a root shape and one approximation of the previous depth at each child position. Agreement means that the two agree wherever the shallower one exposes a node.

## Idea

A tree can therefore have an infinite branch: every finite observation ends at its own depth bound, not necessarily at a leaf of the tree.

## Statements

- [The M-type of a polynomial functor](the-m-type-of-a-polynomial-functor.md) (`PFunctor.M`).

## In Mathlib

- [The record of observations and their consistency condition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/PFunctor/Univariate/M.lean#L144 "PFunctor.MIntl").
- [The parameterised M-type of a multivariate polynomial](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/PFunctor/Multivariate/M.lean#L99 "MvPFunctor.M").
- [Quotienting the polynomial M-type to obtain the coinductive fixed point](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/QPF/Multivariate/Constructions/Cofix.lean#L85 "MvQPF.Cofix").
