# Log-likelihood ratios

For measures $μ$ and $ν$ on the same measurable space, their log-likelihood ratio at $x$ is the real logarithm of the real value of the Radon–Nikodym derivative $dμ/dν$ at $x$. Mathlib converts an infinite derivative to zero and uses $\log 0=0$.

## Idea

A density ratio compares mass on a multiplicative scale: a ratio of two contributes a log-ratio of $\log 2$. The totalized value at zero is a formal convention, not evidence that the two measures give equal weight there.

## Statements

- [The logarithm of a density ratio](the-logarithm-of-a-density-ratio.md) — `MeasureTheory.llr`.
