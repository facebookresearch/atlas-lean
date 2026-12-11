# Negative moments of subcritical Gaussian multiplicative chaos

The total mass of subcritical Gaussian multiplicative chaos on its domain has finite moments of every negative order.

Let $d \ge 1$, let $D \subset \mathbb{R}^d$ be a bounded domain, and let $h$ be a log-correlated Gaussian field on $D$ whose covariance kernel

$$
K(x, y) = \log\frac{1}{|x - y|} + g(x, y)
$$

has $g$ continuous on $\bar D \times \bar D$ and satisfies $\iint K(x, y) f(x) f(y)\, dx\, dy > 0$ for every nonzero smooth function $f$ with compact support in $D$. Let $0 \le \gamma < \sqrt{2d}$, and let $M_\gamma$ be the Gaussian multiplicative chaos of $h$ with respect to Lebesgue measure given by Kahane's theorem. Then $\mathbb{E}[M_\gamma(D)^q] < \infty$ for every $q < 0$.

The case $\gamma = 0$ is included.

## Depends on

- [Log-correlated Gaussian field](log-correlated-gaussian-field.md)
- [Kahane's theorem on subcritical Gaussian multiplicative chaos](kahane-gaussian-multiplicative-chaos-existence.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Small negative moments of subcritical Gaussian multiplicative chaos](gmc-small-negative-moments.md)
- [Kahane's convexity inequality for Gaussian multiplicative chaos](kahane-convexity-inequality.md)
- [Kahane's theorem on subcritical Gaussian multiplicative chaos](kahane-gaussian-multiplicative-chaos-existence.md)

## Remarks

The source's claims beyond the statement above. Berestycki and Powell note that the theorem implies "strict positivity of the measures with probability one" (Section 3.12, p. 113), and that "the tail at zero of $\mathcal{M}(D)$ decays faster than any polynomial" (p. 117). Rhodes and Vargas work with Kahane's chaos $M_\gamma$ of a kernel of σ-positive type $K(x, y) = \ln_+\frac{T}{|x - y|} + g(x, y)$, with $T > 0$ and $g$ bounded and continuous, acting on Lebesgue measure on a domain $D \subset \mathbb{R}^d$ (Section 2.1, (2.5)). Their Theorem 2.12 reads: "Negative Moments. If the measure $M_\gamma$ is non degenerate, that is $\gamma^2 < 2d$, the measure $M_\gamma$ admits finite negative moments of order $p$ for all $p \in \left]-\infty, 0\right[$. More precisely, for any compact nonempty Euclidean ball $A \subset D$ and $p \in \left]-\infty, 0\right[$, we have $E[M_\gamma(A)^p] < +\infty$." They credit its proof to Robert and Vargas (their reference [132]). This is quoted from the arXiv version of the survey, arXiv:1305.6221v1.

## Sources

- N. Berestycki and E. Powell, *Gaussian Free Field and Liouville Quantum Gravity*, Cambridge University Press (2025/2026), [Cambridge University Press](https://doi.org/10.1017/9781009405492); numbering and pages as in arXiv:2404.16642v2: Chapter 3, Section 3.2 (the field and its regularization, pp. 77–80), Section 3.3, Theorem 3.2 (the chaos, p. 81), and Section 3.12, Theorem 3.42 with reference measure $\sigma$ Lebesgue measure on $D$ (p. 116, proof pp. 116–117).
- R. Rhodes and V. Vargas, *Gaussian multiplicative chaos and applications: a review*, Probab. Surv. 11 (2014), 315–392, [Project Euclid](https://doi.org/10.1214/13-PS218); read in its arXiv version, [arXiv:1305.6221v1](https://arxiv.org/abs/1305.6221v1), Section 2.1, (2.5) and Theorem 2.12.
