# The empty semigroup

The empty set, in any universe of types, carries a semigroup structure. Its product is the function from the empty set of ordered pairs to the empty set; there are no triples on which associativity could fail.

## Idea

Unlike a monoid, a semigroup need not supply a distinguished element. Here the product must return an element only when given an input pair, and no such pair exists.

Sources:

- [Mathlib, `instSemigroupPEmpty`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Semigroup.lean#L170 "instSemigroupPEmpty").
- [Mathlib, `Semigroup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Semigroup.lean#L149 "Semigroup").

## Statements

- [Associative multiplication on the empty type](associative-multiplication-on-the-empty-type.md)
