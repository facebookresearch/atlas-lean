# Variance of the coordinate under a real Gaussian law

For $\mu\in\mathbb R$ and $v\ge 0$, let $\gamma_{\mu,v}$ be the [real Gaussian law](gaussian-distribution-on-the-real-line.md) with location parameter $\mu$ and variance parameter $v$. The case $v=0$ is included, with $\gamma_{\mu,0}=\delta_\mu$.

For the coordinate function $X:\mathbb R\to\mathbb R$, $X(x)=x$, its variance under this law is

$$
\operatorname{Var}_{\gamma_{\mu,v}}(X)=v.
$$

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [ProbabilityTheory.variance_fun_id_gaussianReal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Distributions/Gaussian/Real.lean#L544 "ProbabilityTheory.variance_fun_id_gaussianReal").
