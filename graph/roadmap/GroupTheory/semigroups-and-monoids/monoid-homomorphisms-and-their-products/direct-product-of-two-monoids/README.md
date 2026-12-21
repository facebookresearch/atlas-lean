# Direct product of two monoids

For monoids $M$ and $N$, the set of ordered pairs $M\times N$ has a monoid structure with product $(x,y)(x',y')=(xx',yy')$ and identity $(1_M,1_N)$. For any natural number $n$, the $n$th power of a pair is $(x^n,y^n)$.

## Idea

Invertibility can be read one coordinate at a time: a pair is invertible exactly when both coordinates are units, without any commutation assumption on either monoid.

Sources:

- [Mathlib, `Prod.instMonoid`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Prod.lean#L94 "Prod.instMonoid").
- [Mathlib, `Prod.isUnit_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Prod.lean#L648 "Prod.isUnit_iff").

## Statements

- [The monoid law on ordered pairs](the-monoid-law-on-ordered-pairs.md)
- [Recognizing units in the product](recognizing-units-in-the-product.md) — This identifies precisely which elements are invertible for the componentwise product.

## In Mathlib

- [Pair multiplication before imposing any monoid laws](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Notation/Prod.lean#L81 "Prod.mul_def")
- [The componentwise monoid structure with absorbing zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Prod.lean#L44 "Prod.instMonoidWithZero")
- [Projection from a pair of unit groups with a single zero adjoined](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/ProdHom.lean#L73 "MonoidWithZeroHom.fst")
