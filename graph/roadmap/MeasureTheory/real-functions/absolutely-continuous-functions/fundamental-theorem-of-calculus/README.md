# Fundamental theorem of calculus for absolutely continuous functions

If $f \colon \mathbb{R} \to \mathbb{R}$ is absolutely continuous on the closed interval with endpoints $a$ and $b$, then the integral of its derivative from $a$ to $b$ is $f(b) - f(a)$, the derivative being taken where it exists and set to $0$ elsewhere, and the integral being oriented.

## Idea

An absolutely continuous function is differentiable almost everywhere with an interval-integrable derivative, and it is recovered from that derivative: the difference of $f$ and its indefinite integral is absolutely continuous with derivative $0$ almost everywhere, hence constant. Together with the converse that indefinite integrals of interval-integrable functions are absolutely continuous, this characterizes absolutely continuous functions as indefinite Lebesgue integrals.

## In Mathlib

- [AbsolutelyContinuousOnInterval.intervalIntegrable_deriv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/DerivIntegrable.lean#L165 "AbsolutelyContinuousOnInterval.intervalIntegrable_deriv"): the derivative of a function absolutely continuous on the interval is interval integrable.
- [AbsolutelyContinuousOnInterval.ae_differentiableAt](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/AbsolutelyContinuous.lean#L444 "AbsolutelyContinuousOnInterval.ae_differentiableAt"): such a function is differentiable almost everywhere on the interval.
- [IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/AbsolutelyContinuous.lean#L451 "IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral"): conversely, for an interval-integrable function, the indefinite integral with base point $c$ in the interval is absolutely continuous.

## Statements

- [Fundamental theorem of calculus for absolutely continuous functions](fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
