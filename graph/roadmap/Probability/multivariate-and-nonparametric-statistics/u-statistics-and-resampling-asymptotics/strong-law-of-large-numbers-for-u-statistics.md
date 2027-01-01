# Strong law of large numbers for U-statistics

A U-statistic with an integrable kernel converges almost surely and in mean to the kernel's expectation, because it is a reverse martingale with respect to the permutation-invariant $\sigma$-fields and the tail of those $\sigma$-fields is trivial.

**Theorem (Hoeffding's strong law).** Let $(E, \mathcal{E})$ be a measurable space, let $X_1, X_2, \dots$ be i.i.d. $E$-valued random variables, realized as the coordinates of the product space $(E^{\mathbb{N}}, \mathcal{E}^{\otimes\mathbb{N}}, P^{\otimes\mathbb{N}})$, let $h : E^m \to \mathbb{R}$ be a symmetric measurable kernel of order $m \ge 1$ with $\mathbb{E}|h(X_1, \dots, X_m)| < \infty$, and let

$$
U_n = \binom{n}{m}^{-1} \sum_{1 \le i_1 < \dots < i_m \le n} h(X_{i_1}, \dots, X_{i_m}), \qquad n \ge m .
$$

Then $U_n \to \theta = \mathbb{E}h(X_1, \dots, X_m)$ almost surely and in $L^1$.

## Expansion

Let $\mathcal{F}_n$ be the $\sigma$-field of events of $\mathcal{E}^{\otimes\mathbb{N}}$ invariant under all permutations of the first $n$ coordinates (no order structure on $E$ is needed). Averaging over the finite symmetric group gives $U_n = \mathbb{E}[h(X_1, \dots, X_m) \mid \mathcal{F}_n]$ for $n \ge m$, and $\mathcal{F}_n$ decreases in $n$, so $(U_n)$ is a reverse martingale. Lévy's downward theorem gives almost sure and $L^1$ convergence to $\mathbb{E}[h \mid \mathcal{F}_\infty]$, $\mathcal{F}_\infty = \bigcap_n \mathcal{F}_n$, the exchangeable $\sigma$-field; by the Hewitt–Savage zero–one law $\mathcal{F}_\infty$ is trivial under the i.i.d. law, so the limit is the constant $\theta$. The case $m = 1$ recovers Kolmogorov's strong law.

## Depends on

- [U-statistic](../../nonparametric-survival/u-statistics/u-statistic.md)
- [Lln ae and L1](../../laws-of-large-numbers/classical-inequalities-and-limit-theorems/lln-ae-and-l1.md)

## Proof depends on

- [U-statistic](../../nonparametric-survival/u-statistics/u-statistic.md)
- [Lln ae and L1](../../laws-of-large-numbers/classical-inequalities-and-limit-theorems/lln-ae-and-l1.md)
- [Lévy's downward theorem, almost sure convergence](../../martingales/backwards-martingales-and-l-vy-s-downward-theore/levy-downward-ae.md)
- [Hewitt–Savage zero–one law](../../foundations/independence-and-zero-one-laws/hewitt-savage-zero-one-law/hewitt-savage-zero-one-general.md)

## Sources

- R. J. Serfling, "Approximation Theorems of Mathematical Statistics", *Wiley*, 1980, Section 5.4, Theorem A, <https://doi.org/10.1002/9780470316481>.
