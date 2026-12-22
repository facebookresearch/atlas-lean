# Products of families of monoids

Let $I$ be any index set and $(M_i)_{i\in I}$ a family of monoids in a common universe. Their direct product is the monoid of tuples $x$ with $x_i\in M_i$ for each $i$. Its identity has $i$th coordinate $1_{M_i}$, multiplication has $(xy)_i=x_i y_i$, and natural powers have $(x^n)_i=(x_i)^n$. No finiteness or support condition is imposed.

## Idea

To decide whether two tuples commute, compare their entries at each index. Failure to commute in even one coordinate prevents commutation in the product.

Sources:

- [Mathlib, `Pi.monoid`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Pi/Basic.lean#L77 "Pi.monoid").
- [Mathlib, `Pi.commute_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Pi/Lemmas.lean#L241 "Pi.commute_iff").

## Statements

- [The monoid of tuples with coordinatewise multiplication](the-monoid-of-tuples-with-coordinatewise-multipl.md)
- [Commutation of tuples is coordinatewise](commutation-of-tuples-is-coordinatewise.md) — This tests commutation for the product operation and does not even require identities or associativity in the factors.

## In Mathlib

- [Multiplication evaluated in one coordinate](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Notation/Pi/Defs.lean#L63 "Pi.mul_apply")
- [Multiplying finite tuples after inserting a coordinate](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Fin/Tuple.lean#L30 "Fin.insertNth_mul")
- [The product of monoids with absorbing zeros](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Pi.lean#L68 "Pi.monoidWithZero")
