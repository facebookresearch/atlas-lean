# Variance of a real random variable

Let $\mu$ be a measure on a set $\Omega$ with a σ-algebra, and let $X \colon \Omega \to \mathbb{R}$ be a function. Write
$m = \int X \, d\mu$ for its Bochner integral, which is $0$ when $X$ is not integrable. The *extended variance* of $X$
under $\mu$ is the lower Lebesgue integral of the nonnegative function $\omega \mapsto (X(\omega) - m)^2$, that is, the
supremum of the integrals of the measurable simple functions below it, a value in $[0, \infty]$. The *variance*
$\operatorname{Var}_\mu(X)$ is this value when it is finite, and $0$ when it is $\infty$.
Nothing is assumed of $X$ or $\mu$: $\mu$ need not be a probability measure, $m$ is not divided by $\mu(\Omega)$, and $X$
need not be measurable or square-integrable.

Source: Mathlib, [`ProbabilityTheory.variance`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Moments/Variance.lean#L64 "ProbabilityTheory.variance").
