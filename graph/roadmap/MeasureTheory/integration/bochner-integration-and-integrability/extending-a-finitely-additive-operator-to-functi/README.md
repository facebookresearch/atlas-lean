# Extending a finitely additive operator to functions

Let $T$ assign continuous real-linear maps between real normed spaces to sets. Suppose that on measurable sets of finite $μ$-mass it is additive on disjoint pairs and its norm is bounded by a constant times the mass. If the target is complete and $f$ is integrable, its set-function extension at $f$ is the extended operator on $L¹(μ)$ applied to the class of $f$. Mathlib sets the value to zero if either condition fails.

## Idea

A simple function gives a finite recipe: apply the operator for each fibre to its value and add the results. The norm bound lets that recipe extend continuously through $L¹$.

## Statements

- [Evaluation through the L¹ extension](evaluation-through-the-l-extension.md) — `MeasureTheory.setToFun`.

## In Mathlib

- [`Mathlib/MeasureTheory/Integral/SetToL1/L1`: continuous extension to L¹](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/SetToL1/L1.lean#L72 "MeasureTheory.L1.setToL1")
- [`Mathlib/MeasureTheory/Integral/SetToL1/SimpleFunc`: the operator on integrable simple functions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/SetToL1/SimpleFunc.lean#L64 "MeasureTheory.L1.SimpleFunc.setToL1S")
