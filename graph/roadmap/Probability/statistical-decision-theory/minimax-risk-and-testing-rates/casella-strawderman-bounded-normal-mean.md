# Casella–Strawderman minimax estimator of a bounded normal mean

When a normal mean is known to lie in a short interval $[-m, m]$, the minimax estimator is the Bayes rule for the two-point prior on the endpoints, the hyperbolic tangent shrinkage $m\tanh(mx)$, exactly up to a critical radius $m_0 \approx 1.0567$.

**Theorem (Casella–Strawderman).** Let $X \sim N(\theta, 1)$ with $\theta \in [-m, m]$, $m > 0$, and squared error loss. Let $\delta_m(x) = m \tanh(m x)$, the Bayes rule for the two-point prior $\pi_m = \tfrac12(\delta_{-m} + \delta_m)$, and $r_m(\theta) = \mathbb{E}_\theta(\delta_m(X) - \theta)^2$ its risk. Define the critical radius

$$
m_0 = \sup\bigl\{ m > 0 : r_m(\theta) \le r_m(m) \text{ for all } \theta \in [-m, m] \bigr\}.
$$

Then $m_0$ is characterized as the unique solution in $(1, 1.2)$ of the equation $r_m(0) = r_m(m)$ between the centre and endpoint risks, numerically $m_0 = 1.0567\ldots$, and: for $0 < m \le m_0$ the prior $\pi_m$ is least favourable and $\delta_m$ is minimax, with minimax risk $r_m(m)$, and every minimax estimator agrees with $\delta_m$ Lebesgue-almost everywhere; for $m > m_0$ the prior $\pi_m$ is not least favourable and $\delta_m$ is not minimax.

## Expansion

The node needs: the posterior mean $m\tanh(mx)$ for the symmetric two-point prior; the criterion that a Bayes rule whose risk function attains its global maximum over $[-m, m]$ on the support of the prior is minimax with the prior least favourable (by symmetry $r_m(-m) = r_m(m)$ always, so the relevant condition is that $\pm m$ are global maximizers); an analysis of $\theta \mapsto r_m(\theta)$ on $[0, m]$ showing that its maximum is attained at $\theta = 0$ or $\theta = m$, so the condition reduces to $r_m(0) \le r_m(m)$, together with a certified numerical evaluation locating the root of $r_m(0) = r_m(m)$ at $1.0567\ldots$; and almost-everywhere uniqueness, since under squared error the Bayes rule against $\pi_m$ is unique up to sets of marginal (hence Lebesgue) measure zero and any minimax rule is Bayes against the least favourable prior. For $m > m_0$, non-minimaxity of $\delta_m$ is argued as follows: by compactness of $[-m, m]$ a least favourable prior $\pi^\ast$ exists and every minimax rule is Bayes against it, hence equals its posterior mean almost everywhere. If $\delta_m$ were minimax it would be the posterior mean for $\pi^\ast$; in the normal location model the posterior mean $x + (\log g)'(x)$ determines the marginal density $g$ up to a constant, and $g = \pi^\ast * \varphi$ determines $\pi^\ast$ (deconvolution by characteristic functions), so $\pi^\ast = \pi_m$. But then the Bayes risk $r_m(m)$ of $\pi_m$ would equal the minimax value $\sup_\theta r_m(\theta) \ge r_m(0) > r_m(m)$, a contradiction.

## Depends on

- [Finite unequal-cost binary risk](../../bayesian-statistics/decision-theory/finite-binary-risk-eq-avg-risk.md)

## Proof depends on

- [Finite unequal-cost binary risk](../../bayesian-statistics/decision-theory/finite-binary-risk-eq-avg-risk.md)

## Sources

- G. Casella and W. E. Strawderman, "Estimating a bounded normal mean", *The Annals of Statistics*, 1981, Section 2, <https://doi.org/10.1214/aos/1176345527>.
