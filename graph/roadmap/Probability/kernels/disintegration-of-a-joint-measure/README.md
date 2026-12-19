# Disintegration of a joint measure

For measurable spaces $X$ and $Y$, let $\rho$ be a measure on $X\times Y$ with first marginal $\rho_1$. A kernel $Q$ from $X$ to $Y$ is a conditional kernel for $\rho$ if the measure–kernel composition-product of $\rho_1$ and $Q$ equals $\rho$. No s-finiteness is assumed: the product is defined to be zero if either input is not s-finite (a countable sum of finite measures or finite kernels, respectively). For the zero joint measure every kernel satisfies the equation.

## Idea

For a pair of finite random variables this asks whether multiplying the first marginal probabilities by the corresponding conditional probabilities reconstructs the whole joint table.

## Statements

- [Reconstruction from a marginal and a kernel](reconstruction-from-a-marginal-and-a-kernel.md) (`MeasureTheory.Measure.IsCondKernel`)

## In Mathlib

- [`ProbabilityTheory.Kernel.condKernel`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Disintegration/StandardBorel.lean#L406 "ProbabilityTheory.Kernel.condKernel"): constructing conditional kernels with standard Borel outputs.
- [`ProbabilityTheory.lintegral_condKernel`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Disintegration/Integral.lean#L56 "ProbabilityTheory.lintegral_condKernel"): disintegration as an iterated nonnegative integral.
