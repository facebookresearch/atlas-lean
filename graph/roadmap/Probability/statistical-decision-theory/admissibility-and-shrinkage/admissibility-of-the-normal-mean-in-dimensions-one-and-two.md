# Admissibility of the sample mean in dimensions one and two

The observation itself is an admissible estimator of a normal mean under squared error in dimensions one and two, while Stein's phenomenon makes it inadmissible from dimension three on.

**Theorem (Stein; Hodges–Lehmann).** Let $X \sim N_p(\theta, I_p)$ with unknown $\theta \in \mathbb{R}^p$ and loss $L(\theta, a) = \|a - \theta\|^2$. The estimator $\delta_0(X) = X$ has constant risk $p$ and is minimax in every dimension, and it is

$$
\text{admissible if } p \in \{1, 2\}, \qquad \text{inadmissible if } p \ge 3 .
$$

For $p \ge 3$ it is dominated by the James–Stein estimator $\delta^{\mathrm{JS}}(X) = (1 - (p-2)/\|X\|^2) X$ for $X \ne 0$, with $\delta^{\mathrm{JS}}(0) = 0$ (a null event).

## Expansion

Admissibility uses Blyth's method with priors $\pi_n = h_n^2$ and the identity, valid for generalized Bayes rules $\delta_n$ of absolutely continuous priors with marginal $m_n$, $r(\pi_n, X) - r(\pi_n, \delta_n) = \int \|\nabla m_n\|^2/m_n\, dx \le 4\int \|\nabla h_n\|^2\, d\theta$ (Stein's identity and Cauchy–Schwarz). In dimension one take $h_n(\theta) = (1 - |\theta|/n)_+$, so the energy is $2/n \to 0$; in dimension two take the logarithmic cutoff $h_n(\theta) = 1$ for $\|\theta\| \le 1$, $h_n(\theta) = 1 - \log\|\theta\|/\log n$ for $1 \le \|\theta\| \le n$ and $0$ beyond, so the energy is $2\pi/\log n \to 0$. Since $h_n$ increases pointwise to $1$, every nonempty open set has prior mass bounded below for large $n$, and Blyth's criterion applies. Inadmissibility for $p \ge 3$ follows from the James–Stein risk identity.

## Depends on

- [James–Stein dominance](../../statistical-estimation/stein-s-lemma-and-james-stein-estimation/integral-james-stein-risk-lt.md)
- [Blyth's method for proving admissibility](blyth-method-for-admissibility.md)

## Proof depends on

- [James–Stein dominance](../../statistical-estimation/stein-s-lemma-and-james-stein-estimation/integral-james-stein-risk-lt.md)
- [Blyth's method for proving admissibility](blyth-method-for-admissibility.md)

## Sources

- C. Stein, "Inadmissibility of the usual estimator for the mean of a multivariate normal distribution", *Proceedings of the Third Berkeley Symposium on Mathematical Statistics and Probability, Vol. 1*, 1956, Sections 2 and 3, <https://doi.org/10.1525/9780520313880-018>.
- E. L. Lehmann and G. Casella, "Theory of Point Estimation", *Springer*, 1998, Section 5.4, <https://doi.org/10.1007/b98854>.
