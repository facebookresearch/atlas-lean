# Lp seminorms and their comparison

Given an extended nonnegative exponent $p∈[0,∞]$, a measure $μ$, and a function $f$ into a space with an extended norm, its extended $L^p$ seminorm is infinite unless $f$ is almost everywhere strongly measurable. Otherwise it is zero for $p=0$, the essential supremum of the norm for $p=∞$, and the $p$th root of the integral of the $p$th power of the norm for positive finite $p$.

## Idea

The extended value distinguishes a divergent size integral from a finite one without an extra side condition. The essential supremum ignores exceptional sets of measure zero, just as the integral does for finite exponents.

## Statements

- [The extended seminorm of a measurable function](the-extended-seminorm-of-a-measurable-function.md) — `MeasureTheory.eLpNorm`.

## In Mathlib

- [`MeasureTheory.MemLp.eLpNorm_lt_top`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/LpSeminorm/Basic.lean#L37 "MeasureTheory.MemLp.eLpNorm_lt_top"): finiteness for a function in Lp.
- [`MeasureTheory.ofReal_lpNorm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/LpSeminorm/LpNorm.lean#L34 "MeasureTheory.ofReal_lpNorm"): recovering the finite extended seminorm from its real value.
- [`MeasureTheory.eLpNorm_le_mul_eLpNorm_of_ae_le_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/LpSeminorm/Monotonicity.lean#L182 "MeasureTheory.eLpNorm_le_mul_eLpNorm_of_ae_le_mul"): almost-everywhere domination controls the seminorm.
- [`MeasureTheory.eLpNorm_const_smul_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/LpSeminorm/SMul.lean#L43 "MeasureTheory.eLpNorm_const_smul_le"): bounding the seminorm after multiplication by a scalar.
- [`MeasureTheory.eLpNorm_trim`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/LpSeminorm/Trim.lean#L56 "MeasureTheory.eLpNorm_trim"): trimming to a smaller σ-algebra preserves the seminorm for functions strongly measurable there.
