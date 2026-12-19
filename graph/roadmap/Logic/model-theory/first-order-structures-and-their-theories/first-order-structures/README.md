# First-order structures

An interpretation of a language on a type $M$ assigns to each function symbol of arity $n$ a function from $n$-tuples in $M$ to $M$, and to each relation symbol of arity $n$ a predicate on such tuples. This includes arity zero.

## Idea

A language specifies which symbols may occur, not what they mean. Interpreting a nullary function symbol, for example, selects an element of the carrier.

## Statements

- [Interpreting a first-order language (`FirstOrder.Language.Structure`)](interpreting-a-first-order-language.md).

## In Mathlib

- [Bundling a nonempty carrier, its interpretation and satisfaction of a theory](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Bundled.lean#L73 "FirstOrder.Language.Theory.ModelType").
