# Variance as the integral of the squared deviation

Let $\mu$ be a measure on a set $\Omega$ with a σ-algebra, and let $X \colon \Omega \to \mathbb{R}$ be almost everywhere
measurable with respect to $\mu$. Write $m = \int X \, d\mu$ for its Bochner integral. Then the variance of $X$ under
$\mu$ is the Bochner integral of the squared deviation: $\operatorname{Var}_\mu(X) = \int (X - m)^2 \, d\mu$.

Source: Mathlib, [`ProbabilityTheory.variance_eq_integral`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Moments/Variance.lean#L157 "ProbabilityTheory.variance_eq_integral").
