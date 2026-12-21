# The Presburger language of zero, one and addition

The Presburger language has two constant symbols, zero and one, and one binary function symbol, addition. It has no other function symbols and no relation symbols.

## Idea

On the natural numbers, multiplication by a fixed numeral is definable by repeated addition: for example, $y=x+x$ defines doubling. In contrast, no formula defines the graph of $(x,y)\mapsto xy$, even if arbitrary natural-number parameters are allowed.

## Statements

- [An additive first-order signature (`FirstOrder.Language.presburger`)](an-additive-first-order-signature.md).

## In Mathlib

- [Multiplication of two variable natural numbers has no definable graph over any parameter set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Arithmetic/Presburger/Definability.lean#L161 "FirstOrder.Language.presburger.mul_not_definable").
