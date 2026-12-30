# Expectation of the coordinate under a real Gaussian law

Let $\mu\in\mathbb R$ and $v\ge 0$. Write $\gamma_{\mu,v}$ for the [real Gaussian law](gaussian-distribution-on-the-real-line.md) with location parameter $\mu$ and variance parameter $v$. For $v=0$ this is the point mass at $\mu$.

The expectation of the coordinate is

$$
\int_{\mathbb R} x\,d\gamma_{\mu,v}(x)=\mu.
$$

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [ProbabilityTheory.integral_id_gaussianReal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Distributions/Gaussian/Real.lean#L534 "ProbabilityTheory.integral_id_gaussianReal").
