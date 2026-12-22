# Product bases

Given bases of two modules over the same semiring, their product module has a basis indexed by the disjoint union of the index sets. It sends an index from the first basis to its vector in the first factor and zero in the second, and an index from the second basis to zero in the first factor and its vector in the second.

## Idea

Each coordinate in a pair can be expanded separately. The disjoint union keeps the coefficient families apart even if the original bases used the same labels.

## Statements

- [Coordinates on a product of modules](coordinates-on-a-product-of-modules.md)

## In Mathlib

- [`Module.Free.directSum`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/DirectSum/Basis.lean#L31 "Module.Free.directSum"): Freeness of a direct sum with free summands.
