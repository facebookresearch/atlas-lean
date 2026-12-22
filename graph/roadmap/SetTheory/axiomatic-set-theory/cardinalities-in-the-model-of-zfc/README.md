# Cardinalities in the model of ZFC

For a ZFC set $x$ built at universe level $u$, its cardinality is the cardinal of a type in level $u$ equivalent to the type of its members. It is thus a cardinal at level $u$, even though the ambient type of all such ZFC sets lives one level higher.

## Idea

Counting pre-set indices instead would depend on the presentation: repeated indices can represent the same member. Counting members avoids that problem.

## Statements

- [The cardinal of the elements of a ZFC set (`ZFSet.card`)](the-cardinal-of-the-elements-of-a-zfc-set.md).

## In Mathlib

- [Lifting the small cardinal gives the cardinal of the original type of members](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/ZFC/Cardinal.lean#L38 "ZFSet.cardinalMk_coe_sort").
