# The logarithm of a density ratio

For measures $μ$ and $ν$ on the same measurable space, their log-likelihood ratio at $x$ is the real logarithm of the real value of the Radon–Nikodym derivative $dμ/dν$ at $x$. Here $dμ/dν$ is the density $f$ in a chosen Lebesgue decomposition $μ=ξ+f·ν$, where $ξ$ is singular with respect to $ν$. If no such decomposition exists, the derivative is the zero function. Mathlib converts an infinite derivative to zero and uses $\log 0=0$.

Source: Mathlib, [`MeasureTheory.llr`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/LogLikelihoodRatio.lean#L36 "MeasureTheory.llr").
