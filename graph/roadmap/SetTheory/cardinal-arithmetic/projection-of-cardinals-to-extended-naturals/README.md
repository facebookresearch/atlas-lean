# Projection of cardinals to extended naturals

There is an order-preserving semiring homomorphism from cardinals to extended natural numbers. It takes a finite cardinal to its natural number and sends every infinite cardinal to infinity; it preserves zero, one, addition and multiplication.

## Idea

The projection cannot tell a countably infinite set from the real line. It can still distinguish a set of four elements from either one, which is useful when only finite counts matter.

## Statements

- [Forgetting distinctions between infinite sizes (`Cardinal.toENat`)](forgetting-distinctions-between-infinite-sizes.md).

## In Mathlib

- [The natural-number projection sends infinite cardinalities to zero instead](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/Cardinal/ToNat.lean#L31 "Cardinal.toNat").
- [Converting the extended-natural size of a type through extended nonnegative reals to a real agrees with its natural-number size](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/Cardinal/ENNReal.lean#L19 "ENNReal.toReal_enatCard").
