# Positive moments of subcritical Gaussian multiplicative chaos

The mass that subcritical Gaussian multiplicative chaos gives an open set has finite moments of every order $q$ with $0 < q < 2d/\gamma^2$.

Let $d \ge 1$, let $D \subset \mathbb{R}^d$ be a bounded domain, and let $h$ be a log-correlated Gaussian field on $D$ whose covariance kernel

$$
K(x, y) = \log\frac{1}{|x - y|} + g(x, y)
$$

has $g$ continuous on $\bar D \times \bar D$ and satisfies $\iint K(x, y) f(x) f(y)\, dx\, dy > 0$ for every nonzero smooth function $f$ with compact support in $D$. Let $0 < \gamma < 2$ with $\gamma < \sqrt{2d}$, and let $M_\gamma$ be the Gaussian multiplicative chaos of $h$ with respect to Lebesgue measure given by Kahane's theorem. Then for every open set $S \subseteq D$ and every $q$ with

$$
0 < q < \frac{2d}{\gamma^2},
$$

the expected value $\mathbb{E}[M_\gamma(S)^q]$ is finite.

The source states this theorem for $\gamma \in (0, 2)$. For $d \ge 3$ that is only part of the range $0 \le \gamma < \sqrt{2d}$ in which Kahane's theorem defines $M_\gamma$.

## Depends on

- [Log-correlated Gaussian field](log-correlated-gaussian-field.md)
- [Kahane's theorem on subcritical Gaussian multiplicative chaos](kahane-gaussian-multiplicative-chaos-existence.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Kahane's theorem on subcritical Gaussian multiplicative chaos](kahane-gaussian-multiplicative-chaos-existence.md)
- [Kahane's convexity inequality for Gaussian multiplicative chaos](kahane-convexity-inequality.md)

## Expansion

Link the exactly scale-invariant log-correlated field of Berestycki and Powell (Theorem 3.23: for fixed $R > 0$ and every $\lambda < 1$, the field $(X_{\lambda\varepsilon, R}(\lambda x))_{x \in B(0, R/2)}$ has the law of $(\Omega_\lambda + X_{\varepsilon, R}(x))_{x \in B(0, R/2)}$, where $\Omega_\lambda$ is an independent centred Gaussian variable of variance $\log(1/\lambda)$), and the scaling estimate for the moments of the regularized chaos of small balls that Kahane's convexity inequality derives from it, displays (3.53)–(3.55) in the proof of Theorem 3.27. The proof of Theorem 3.30 uses that estimate in Lemma 3.31, beside Lemmas 3.32 and 3.33.

## Remarks

The source's claims beyond the statement above. Rhodes and Vargas work with Kahane's chaos $M_\gamma$ of a kernel of σ-positive type $K(x, y) = \ln_+\frac{T}{|x - y|} + g(x, y)$, with $T > 0$ and $g$ bounded and continuous, acting on Lebesgue measure on a domain $D \subset \mathbb{R}^d$ (Section 2.1, (2.5)). Their Theorem 2.11 reads: "Positive Moments. [Kahane, 1985]. If the measure $M_\gamma$ is non degenerate, that is $\gamma^2 < 2d$, the measure $M_\gamma$ admits finite positive moments of order $p$ for all $p \in \left]0, \frac{2d}{\gamma^2}\right[$. More precisely, for all compact set $A \subset D$ and $p \in \left]0, \frac{2d}{\gamma^2}\right[$, we have $E[M_\gamma(A)^p] < +\infty$." This is quoted from the arXiv version of the survey, arXiv:1305.6221v1.

## Sources

- N. Berestycki and E. Powell, *Gaussian Free Field and Liouville Quantum Gravity*, Cambridge University Press (2025/2026), [Cambridge University Press](https://doi.org/10.1017/9781009405492); numbering and pages as in arXiv:2404.16642v2: Chapter 3, Section 3.2 (the field and its regularization, pp. 77–80), Section 3.3, Theorem 3.2 (the chaos, p. 81), and Section 3.9, Theorem 3.30 (p. 104, proof pp. 105–108).
- R. Rhodes and V. Vargas, *Gaussian multiplicative chaos and applications: a review*, Probab. Surv. 11 (2014), 315–392, [Project Euclid](https://doi.org/10.1214/13-PS218); read in its arXiv version, [arXiv:1305.6221v1](https://arxiv.org/abs/1305.6221v1), Section 2.1, (2.5) and Theorem 2.11.
