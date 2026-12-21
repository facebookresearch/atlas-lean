# Submonoids

Let $M$ be a set with a binary multiplication and a two-sided identity $1$; the multiplication need not be associative. A submonoid is a subset $S\subseteq M$ containing $1$ such that $xy\in S$ whenever $x,y\in S$. Its identity and multiplication are the restrictions of those of $M$.

## Idea

To construct a submonoid from a collection of generators in an associative monoid, take the products of all finite words in those generators. The empty word supplies the identity even if there are no generators.

Sources:

- [Mathlib, `Submonoid`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Submonoid/Defs.lean#L87 "Submonoid").
- [Mathlib, `Submonoid.closure_eq_image_prod`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Submonoid/Membership.lean#L255 "Submonoid.closure_eq_image_prod").

## Statements

- [Identity-containing subsets closed under multiplication](identity-containing-subsets-closed-under-multipl.md)
- [The least submonoid containing a set](the-least-submonoid-containing-a-set.md) — This constructs a submonoid from arbitrary generators without assuming that the generators already contain the identity or are closed under multiplication.
- [Finite words describe a generated submonoid](finite-words-describe-a-generated-submonoid.md) — For associative multiplication this gives an explicit membership test for the submonoid constructed from generators.

## In Mathlib

- [Closure under ordered finite products](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Submonoid/BigOperators.lean#L107 "Submonoid.list_prod_mem")
- [Membership using finitely supported exponents for a family in a commutative monoid](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Submonoid/Finsupp.lean#L43 "Submonoid.mem_closure_range_iff")
