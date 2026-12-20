# Products of subsets of groups

Let $X$ be a set with a binary multiplication. For subsets $S,T\subseteq X$, their pointwise product is the set $ST=\{st:s\in S,\ t\in T\}$. This definition allows either factor to be empty.

## Idea

Choose the left factor from the first set and the right factor from the second. The order of the two choices is part of the operation.

## Statements

- [Pointwise multiplication of sets](pointwise-product.md) — `Set.mul`.
- [Membership in an ordered product of sets](ordered-products.md)

## In Mathlib

- [Membership in a power of a set in a commutative monoid](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Pointwise/Set/BigOperators.lean#L84 "Set.mem_pow_iff_prod")
- [Multiplication over a union of left factors](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Pointwise/Set/Lattice.lean#L72 "Set.iUnion_mul")
- [Multiplying a nonempty set by the singleton zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Pointwise/Set/Basic.lean#L43 "Set.Nonempty.mul_zero")
