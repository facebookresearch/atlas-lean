# Recovering a kernel from its Radon–Nikodym derivative

Let $P,Q:X\to Y$ be finite kernels and assume that $X$ is countable or the measurable space $Y$ is countably generated. At an input $x$ where $P(x)$ is absolutely continuous with respect to $Q(x)$ (every $Q(x)$-null event is $P(x)$-null), integrating the kernel Radon–Nikodym derivative of $P$ with respect to $Q$ over a measurable event $A$ against $Q(x)$ gives $P(x,A)$, the mass of $A$ at input $x$.

## Idea

Absolute continuity rules out mass invisible to the reference measure. The input remains fixed during this integral, but the derivative is chosen as a function of both input and output.

## Statements

- [Integrating a conditional density on an event](integrating-a-conditional-density-on-an-event.md) (`ProbabilityTheory.Kernel.setLIntegral_rnDeriv`)
- [Joint measurability of the kernel Radon–Nikodym derivative](joint-measurability-of-the-kernel-radon-nikodym-derivative.md) (`ProbabilityTheory.Kernel.measurable_rnDeriv`): the derivative is a function of input and output together.
- [The kernel Radon–Nikodym derivative at a fixed input](the-kernel-radon-nikodym-derivative-at-a-fixed-input.md) (`ProbabilityTheory.Kernel.rnDeriv_eq_rnDeriv_measure`): at each input it is a version of the derivative of the two measures.
- [The kernel Radon–Nikodym derivative is almost everywhere finite](the-kernel-radon-nikodym-derivative-is-almost-everywhere-finite.md) (`ProbabilityTheory.Kernel.rnDeriv_ne_top`)

## In Mathlib

- [`ProbabilityTheory.rnDeriv_compProd`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Composition/RadonNikodym.lean#L114 "ProbabilityTheory.rnDeriv_compProd"): factoring a joint Radon–Nikodym derivative.
- [`MeasureTheory.Measure.absolutelyContinuous_compProd_right_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Composition/AbsolutelyContinuous.lean#L85 "MeasureTheory.Measure.absolutelyContinuous_compProd_right_iff"): testing absolute continuity of joint measures through their conditional measures.
- [`ProbabilityTheory.Kernel.density`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Disintegration/Density.lean#L422 "ProbabilityTheory.Kernel.density"): a parameter-dependent density for sections of a joint kernel.
