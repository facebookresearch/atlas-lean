# Chow–Robbins sequential fixed-width confidence intervals

For any distribution with finite variance, a purely sequential rule that stops once the sample size exceeds the estimated optimal size gives fixed-width intervals that are asymptotically exact in coverage, and under slightly more than two moments also asymptotically efficient in expected sample size.

**Theorem (Chow–Robbins).** Let $X_1, X_2, \dots$ be i.i.d. with unknown mean $\mu$ and unknown variance $0 < \sigma^2 < \infty$, fix $0 < \alpha < 1$, let $(a_n)$ be positive constants with $a_n \to z = \Phi^{-1}(1 - \alpha/2)$, let $s_n^2$ be the sample variance and, for half-width $d > 0$ and a fixed $n_0 \ge 2$,

$$
N_d = \inf\Bigl\{ n \ge n_0 : n \ge \frac{a_n^2}{d^2}\Bigl(s_n^2 + \frac{1}{n}\Bigr) \Bigr\}.
$$

Then $N_d < \infty$ almost surely, and as $d \to 0$, with $n_d^\ast = z^2\sigma^2/d^2$,

$$
\frac{N_d}{n_d^\ast} \to 1 \ \text{a.s.}, \qquad \mathbb{P}\bigl(|\bar X_{N_d} - \mu| \le d\bigr) \to 1 - \alpha .
$$

If moreover $\mathbb{E}|X_1|^{2+\varepsilon} < \infty$ for some $\varepsilon > 0$, then $\mathbb{E}N_d / n_d^\ast \to 1$.

## Expansion

The node needs: the strong law $s_n^2 \to \sigma^2$, giving $N_d < \infty$ and $N_d/n_d^\ast \to 1$ almost surely; Anscombe's theorem for randomly indexed sample means, giving $\sqrt{N_d}(\bar X_{N_d} - \mu)/\sigma \rightsquigarrow N(0,1)$ and hence the coverage limit; and, for the expectation, uniform integrability of $d^2 N_d$: from the definition, $d^2(N_d - 1) \le \sup_n a_n^2\,(\sup_{n \ge 2} s_n^2 + 1)$ when $N_d > n_0$, and $s_n^2$ is a U-statistic with kernel $(x - y)^2/2$, hence a reverse martingale, so Doob's maximal inequality in $L^{1+\varepsilon/2}$ gives $\mathbb{E}\sup_n s_n^2 < \infty$ under the $2 + \varepsilon$ moment; dominated convergence then yields $\mathbb{E}N_d/n_d^\ast \to 1$.

## Depends on

- [Exact coverage of the one-sample t interval](../../../linear-models-multivariate/student-s-t-and-snedecor-s-f-distributions/normal-theory/one-sample-t-interval-coverage-eq.md)
- [Stein's two-stage fixed-width confidence interval](stein-two-stage-fixed-width-confidence-interval.md)

## Proof depends on

- [Exact coverage of the one-sample t interval](../../../linear-models-multivariate/student-s-t-and-snedecor-s-f-distributions/normal-theory/one-sample-t-interval-coverage-eq.md)
- [Stein's two-stage fixed-width confidence interval](stein-two-stage-fixed-width-confidence-interval.md)
- [Lln ae and L1](../../../laws-of-large-numbers/classical-inequalities-and-limit-theorems/lln-ae-and-l1.md)
- [Backwards martingale convergence theorem, almost sure convergence](../../../martingales/backwards-martingales-and-l-vy-s-downward-theore/backwards-martingale-ae-tendsto.md)

## Sources

- Y. S. Chow and H. Robbins, "On the asymptotic theory of fixed-width sequential confidence intervals for the mean", *The Annals of Mathematical Statistics*, 1965, Theorem 1, <https://doi.org/10.1214/aoms/1177700156>.
