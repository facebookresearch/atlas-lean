# Measurability of a kernel integral

For a kernel $P:X\to Y$ and a measurable function $f:Y\to[0,\infty]$, the extended nonnegative integral $x\mapsto\int f(y)\,P(x,dy)$ is measurable.

## Idea

For an indicator this map just evaluates the kernel on one event. Nonnegative simple functions give finite weighted sums of these evaluations, and measurable functions are reached by increasing limits.

## Statements

- [Integrating a nonnegative measurable function](integrating-a-nonnegative-measurable-function.md) (`Measurable.lintegral_kernel`)

## In Mathlib

- [Strong measurability for a vector-valued kernel integral (`MeasureTheory.StronglyMeasurable.integral_kernel`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/MeasurableIntegral.lean#L54 "MeasureTheory.StronglyMeasurable.integral_kernel").
- [Evaluation at the chosen output when integrating a deterministic kernel (`ProbabilityTheory.Kernel.integral_deterministic`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Integral.lean#L60 "ProbabilityTheory.Kernel.integral_deterministic").
- [Restricting the outer integral of an iterated kernel integral (`ProbabilityTheory.Kernel.integral_integral_indicator`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/SetIntegral.lean#L26 "ProbabilityTheory.Kernel.integral_integral_indicator").
- [Iterated integration for a kernel composition-product (`ProbabilityTheory.integral_compProd`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Composition/IntegralCompProd.lean#L231 "ProbabilityTheory.integral_compProd").
