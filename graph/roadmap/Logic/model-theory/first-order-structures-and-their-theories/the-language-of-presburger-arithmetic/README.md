# The language of Presburger arithmetic

The Presburger language has two constant symbols, zero and one, and one binary function symbol, addition. It has no other function symbols and no relation symbols.

## Idea

The lack of a multiplication symbol constrains what can be expressed about natural numbers. The classification of definable sets below describes that constraint in finite powers.

## Statements

- [An additive first-order signature](an-additive-first-order-signature.md) (`FirstOrder.Language.presburger`).

## In Mathlib

- [Presburger-definable sets of tuples of naturals in finitely many coordinates are precisely the semilinear sets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Arithmetic/Presburger/Definability.lean#L147 "FirstOrder.Language.presburger.definable_iff_isSemilinearSet").
