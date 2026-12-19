# Measure subtraction as an infimum

For measures $μ$ and $ν$ on the same measurable space, $μ-ν$ is the infimum of all measures $δ$ such that $μ≤δ+ν$, in the order on measures.

## Idea

The inequality compares how much mass is needed in addition to $ν$ to dominate $μ$. The infimum is taken among measures rather than separately subtracting their values on each set.

## Statements

- [The order formula for subtracting measures](the-order-formula-for-subtracting-measures.md) — `MeasureTheory.Measure.sub_def`.

## In Mathlib

- [`Mathlib/MeasureTheory/Measure/CompleteLattice`: comparison of measures by their values on measurable sets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/CompleteLattice.lean#L44 "MeasureTheory.Measure.le_iff")
- [`Mathlib/MeasureTheory/Measure/SubFinite`: the order test for a difference of finite measures](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/SubFinite.lean#L38 "MeasureTheory.Measure.sub_le_iff_le_add")
