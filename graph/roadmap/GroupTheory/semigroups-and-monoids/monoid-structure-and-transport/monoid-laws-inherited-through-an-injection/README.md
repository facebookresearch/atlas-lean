# Monoid laws inherited through an injection

Let $X$ be a set with a multiplication, a distinguished element $1_X$ and an operation of raising its elements to natural powers; do not assume their laws. Let $f:X\to M$ be an injection into a monoid which preserves $1$, multiplication and every natural power. These operations on $X$ then give it a monoid structure with identity $1_X$.

## Idea

An equation between elements of $X$ can be checked after applying $f$. For example, associativity in the target equates the images of the two products of three elements, and injectivity equates the products in $X$.

Sources:

- [Mathlib, `Function.Injective.monoid`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/InjSurj.lean#L136 "Function.Injective.monoid").
- [Mathlib, `Function.Injective.semigroup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/InjSurj.lean#L51 "Function.Injective.semigroup").

## Statements

- [Monoid structure from an injective operation-preserving map](monoid-structure-from-an-injective-operation-pre.md)
- [Reflecting associativity without an identity](reflecting-associativity-without-an-identity.md) — This supplies the associativity part of the monoid construction without requiring identity or power operations.

## In Mathlib

- [Monoid laws for function-like types with pointwise operations](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/FunLike.lean#L161 "FunLike.monoid")
- [The injection construction when the maps preserve zero as well](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/InjSurj.lean#L122 "Function.Injective.monoidWithZero")
- [Monoid-with-zero laws for function-like types with pointwise operations](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/FunLike.lean#L83 "FunLike.monoidWithZero")
