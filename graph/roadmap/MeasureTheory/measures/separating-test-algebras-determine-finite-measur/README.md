# Separating test algebras determine finite measures

Let $X$ be a Polish space with its Borel σ-algebra and $K$ a real-like or complex-like scalar field (`RCLike` in Mathlib). Let $A$ be a unital $K$-subalgebra of bounded continuous $K$-valued functions on $X$, closed under conjugation, that separates points: for any two distinct points some member takes different values there. If two finite measures on $X$ have equal integrals for every member of $A$, they are equal.

## Idea

On $[0,1]$, the function $f(x)=x$ separates points, but its integral is $1/2$ for both $\delta_{1/2}$ and $\tfrac12(\delta_0+\delta_1)$. An algebra containing $f$ also contains $f^2$, whose integrals are $1/4$ and $1/2$, respectively.

In general, choose a compact set outside which both measures have arbitrarily small mass; this is possible for finite Borel measures on a Polish space. Stone–Weierstrass gives uniform approximation on that set by the separating unital algebra closed under conjugation. The proof damps the approximating functions to control their contributions off the compact set, then lets the damping tend to zero. The measures therefore agree on integrals of every bounded continuous function, and [those integrals determine a finite measure](../regular-measures/measures-determined-by-continuous-integrals.md).

## Statements

- [Finite measures agreeing on a separating algebra](finite-measures-agreeing-on-a-separating-algebra.md) — `MeasureTheory.ext_of_forall_mem_subalgebra_integral_eq_of_polish`.

## In Mathlib

- [`Mathlib/MeasureTheory/Measure/HasOuterApproxClosed`: determination by bounded nonnegative continuous tests](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/HasOuterApproxClosed.lean#L256 "MeasureTheory.ext_of_forall_lintegral_eq_of_IsFiniteMeasure")
- [`Mathlib/MeasureTheory/Measure/HasOuterApproxClosedProd`: product tests on finite products of spaces](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/HasOuterApproxClosedProd.lean#L78 "Measure.ext_of_lintegral_prod_mul_prod_boundedContinuousFunction")
