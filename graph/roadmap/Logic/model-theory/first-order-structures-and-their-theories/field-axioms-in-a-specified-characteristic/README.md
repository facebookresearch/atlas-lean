# Field axioms in a specified characteristic

For a natural number $p$, start with the first-order field axioms in the ring language. For $p=0$ adjoin, for every prime $q$, the sentence that the numeral $q$ is not zero. For prime $p$ adjoin the sentence that the numeral $p$ equals zero. For a nonzero nonprime $p$ adjoin falsity.

## Idea

The field with two elements satisfies the sentence saying $1+1=0$. It therefore fails the characteristic-zero theory at the prime two, without needing to test any of the other prime sentences.

## Statements

- [Selecting characteristic by ring sentences](selecting-characteristic-by-ring-sentences.md) (`FirstOrder.Language.Theory.fieldOfChar`).

## In Mathlib

- [The base field theory, formed from the ring-language sentences for the field axioms](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Algebra/Field/Basic.lean#L80 "FirstOrder.Language.Theory.field").
