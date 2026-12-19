# Disintegration of a joint measure

A kernel $Q:X\to Y$ is a conditional kernel for a measure $\rho$ on $X\times Y$ if the composition-product of its first marginal $\rho_1$ with $Q$ equals $\rho$.

## Idea

For a pair of finite random variables this asks whether multiplying the first marginal probabilities by the corresponding conditional probabilities reconstructs the whole joint table.

## Statements

- [Reconstruction from a marginal and a kernel](reconstruction-from-a-marginal-and-a-kernel.md) (`MeasureTheory.Measure.IsCondKernel`)

## In Mathlib

- [Constructing conditional kernels with standard Borel outputs (`ProbabilityTheory.Kernel.condKernel`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Disintegration/StandardBorel.lean#L406 "ProbabilityTheory.Kernel.condKernel").
- [Disintegration as an iterated nonnegative integral (`ProbabilityTheory.lintegral_condKernel`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Disintegration/Integral.lean#L56 "ProbabilityTheory.lintegral_condKernel").
