# Pointwise addition of finitely supported functions

For finitely supported functions $f,g$ on the same domain with values in a type with addition and a two-sided zero, the value of their sum at any index $i$ is $f(i)+g(i)$.

## Idea

A coordinate outside both supports contributes zero; a coordinate inside their union may also vanish through cancellation.

## Statements

- [Pointwise addition of finitely supported functions (`Finsupp.add_apply`)](the-statement-in-detail.md).

## In Mathlib

- [The support of a finite sum is contained in the union of the summand supports](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finsupp/BigOperators.lean#L55 "Finset.support_sum_subset").
