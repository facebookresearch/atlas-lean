# Maps of first-order languages

A map of languages assigns to every function symbol a function symbol of the same arity in the target language and to every relation symbol a relation symbol of the same arity in the target.

## Idea

One can read a target-language structure in the source language by interpreting each symbol through its assigned target symbol.

## Statements

- [An arity-preserving translation of symbols (`FirstOrder.Language.LHom`)](an-arity-preserving-translation-of-symbols.md).

## In Mathlib

- [Pulling an interpretation back along the map of languages](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/LanguageMap.lean#L69 "FirstOrder.Language.LHom.reduct").
