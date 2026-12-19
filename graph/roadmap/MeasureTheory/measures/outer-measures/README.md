# Outer measures

An outer measure on a set $X$ assigns each subset a value in $[0,∞]$. It gives the empty set value zero and is monotone under inclusion. For each sequence of pairwise disjoint sets, the value of their union is at most the sum of their values.

## Idea

Unlike a measure on a σ-algebra, an outer measure can be evaluated on every subset. Its axiom bounds a union from above; it does not require equality even when the sets are disjoint.

## Statements

- [A subadditive size on all subsets](a-subadditive-size-on-all-subsets.md) — `MeasureTheory.OuterMeasure`.

## In Mathlib

- [`Mathlib/MeasureTheory/OuterMeasure/Basic`: subadditivity for arbitrary countable families](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/OuterMeasure/Basic.lean#L64 "MeasureTheory.measure_iUnion_le")
- [`Mathlib/MeasureTheory/OuterMeasure/Operations`: suprema of outer measures evaluated on a set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/OuterMeasure/Operations.lean#L167 "MeasureTheory.OuterMeasure.sSup_apply")
