# Almost everywhere measurable functions

Let $X$ and $Y$ be measurable spaces and $μ$ a measure on $X$. A function $f:X→Y$ is almost everywhere measurable with respect to $μ$ if there exists a measurable $g:X→Y$ with $f(x)=g(x)$ for $μ$-almost every $x$.

## Idea

For the zero measure even a function with a nonmeasurable fibre can have a measurable representative: a constant map to one of its values agrees with it almost everywhere, since the entire domain has measure zero.

## Statements

- [Agreement with a measurable representative](agreement-with-a-measurable-representative.md) — `AEMeasurable`.

## In Mathlib

- [`Mathlib/MeasureTheory/Measure/AEMeasurable`: equivalence with measurability for a complete measure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/AEMeasurable.lean#L245 "aemeasurable_iff_measurable")
- [`Mathlib/MeasureTheory/Function/AEMeasurableOrder`: an order criterion using measurable supersets of level sets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/AEMeasurableOrder.lean#L38 "MeasureTheory.aemeasurable_of_exist_almost_disjoint_supersets")
- [`Mathlib/MeasureTheory/Function/AEMeasurableSequence`: representatives for an indexed family](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/AEMeasurableSequence.lean#L41 "aeSeq")
