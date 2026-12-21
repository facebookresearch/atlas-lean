# Rectangle masses from a conditional CDF

Let $\rho$ be a finite measure on $X\times\mathbb R$ and $\rho_1$ its first marginal. For each real $r$ and each measurable $A\subseteq X$, integrating the conditional probability of the interval $(-\infty,r]$ at the conditioning input over $A$ against $\rho_1$ gives the real mass of $A\times(-\infty,r]$ under $\rho$.

## Idea

Thresholds reduce the second coordinate to yes-or-no events. Varying the input set as well as the threshold tests where the joint measure puts its mass.

## Statements

- [Integrating a conditional distribution function](integrating-a-conditional-distribution-function.md) (`ProbabilityTheory.setIntegral_condCDF`)

## In Mathlib

- [`ProbabilityTheory.IsCondKernelCDF.toKernel`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Disintegration/CDFToKernel.lean#L452 "ProbabilityTheory.IsCondKernelCDF.toKernel"): converting conditional Stieltjes functions into a kernel on the real line.
- [`StieltjesFunction.measurable_measure`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Disintegration/MeasurableStieltjes.lean#L54 "StieltjesFunction.measurable_measure"): measurable dependence of Stieltjes measures on their parameter.
