# Encoding dependent finite support by its entries

For an index type with decidable equality and fibres with zero and decidable nonzero predicates, dependent finite-support functions are equivalent to pairs consisting of a finite set of indices and a nonzero fibre value at each of those indices. The forward map records the support and its values, and the inverse fills the omitted coordinates with zero.

## Idea

Finite data of this form can be encoded whenever both the indices and the fibre values can be encoded.

## Statements

- [Encoding dependent finite support by its entries (`DFinsupp.sigmaFinsetFunEquiv`)](the-construction-in-detail.md).

## In Mathlib

- [Encoding the dependent family via a finite support and nonzero entries](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/DFinsupp/Encodable.lean#L21 "Encodable").
- [The encoding for a constant fibre](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finsupp/Encodable.lean#L22 "Encodable").
