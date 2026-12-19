# Separating test algebras determine finite measures

Let $X$ be a Polish space with its Borel σ-algebra and $K$ a real-like or complex-like scalar field (`RCLike` in Mathlib). Let $A$ be a unital $K$-subalgebra of bounded continuous $K$-valued functions on $X$, closed under conjugation, that separates points: for any two distinct points some member takes different values there. If two finite measures on $X$ have equal integrals for every member of $A$, they are equal.

## Idea

For two distinct points, a separating function already distinguishes the Dirac measures at those points: integrating it against either mass reads off the corresponding value. The theorem applies the same separation principle to arbitrary finite measures.

## Statements

- [Finite measures agreeing on a separating algebra](finite-measures-agreeing-on-a-separating-algebra.md) — `MeasureTheory.ext_of_forall_mem_subalgebra_integral_eq_of_polish`.

## In Mathlib

- [`Mathlib/MeasureTheory/Measure/HasOuterApproxClosed`: determination by bounded nonnegative continuous tests](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/HasOuterApproxClosed.lean#L256 "MeasureTheory.ext_of_forall_lintegral_eq_of_IsFiniteMeasure")
- [`Mathlib/MeasureTheory/Measure/HasOuterApproxClosedProd`: product tests on finite products of spaces](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/HasOuterApproxClosedProd.lean#L78 "Measure.ext_of_lintegral_prod_mul_prod_boundedContinuousFunction")
