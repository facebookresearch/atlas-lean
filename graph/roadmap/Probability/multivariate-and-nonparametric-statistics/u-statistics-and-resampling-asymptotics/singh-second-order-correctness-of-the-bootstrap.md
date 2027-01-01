# Singh's second-order correctness of the bootstrap

For non-lattice data with three moments, the bootstrap distribution of the standardized mean approximates the true sampling distribution with error $o(n^{-1/2})$; for nonzero skewness this improves strictly on the normal approximation, whose error is then of order $n^{-1/2}$.

**Theorem (Singh).** Let $X_1, X_2, \dots$ be i.i.d. real with mean $\mu$, variance $\sigma^2 > 0$, $\mathbb{E}|X_1|^3 < \infty$, and a non-lattice distribution. Let $\bar X_n$, $s_n^2$ be the sample mean and variance (divisor $n$), let $X_1^\ast, \dots, X_n^\ast$ be i.i.d. draws from the empirical distribution $\mathbb{F}_n$, and $\bar X_n^\ast$ their mean (the standardized bootstrap mean is set to $0$ when $s_n = 0$). Then

$$
\sqrt{n}\,\sup_{x \in \mathbb{R}} \Bigl| \mathbb{P}^\ast\Bigl( \frac{\sqrt n(\bar X_n^\ast - \bar X_n)}{s_n} \le x \Bigr) - \mathbb{P}\Bigl( \frac{\sqrt n(\bar X_n - \mu)}{\sigma} \le x \Bigr) \Bigr| \to 0 \quad \text{almost surely},
$$

whereas $\sqrt n \sup_x |\mathbb{P}(\sqrt n(\bar X_n - \mu)/\sigma \le x) - \Phi(x)|$ does not tend to zero unless the third cumulant vanishes. If the distribution is lattice, the bootstrap error is almost surely $O(n^{-1/2})$ but not $o(n^{-1/2})$ in general.

## Expansion

The node needs: the one-term Edgeworth expansion $\mathbb{P}(\sqrt n(\bar X_n - \mu)/\sigma \le x) = \Phi(x) - \frac{\kappa_3}{6\sigma^3\sqrt n}(x^2 - 1)\varphi(x) + o(n^{-1/2})$ uniformly, valid under the non-lattice condition and three moments (Esseen); a conditional Edgeworth expansion for the bootstrap mean with the empirical third cumulant, valid almost surely, whose proof uses smoothing of the characteristic function of $\mathbb{F}_n$ and the strong law; and the almost sure convergence of the empirical skewness to the population skewness, so that the $n^{-1/2}$ terms of the two expansions cancel.

## Depends on

- [Bickel–Freedman bootstrap central limit theorem for the mean](../../statistical-estimation/bootstrap-and-the-mallows-metric/bootstrap-mean-tendsto-gaussian-real.md)
- [Berry–Esseen theorem with constant 42](../../central-limit-theorems/berry-esseen-theorem/berry-esseen-bound/berry-esseen-explicit.md)

## Proof depends on

- [Bickel–Freedman bootstrap central limit theorem for the mean](../../statistical-estimation/bootstrap-and-the-mallows-metric/bootstrap-mean-tendsto-gaussian-real.md)
- [Berry–Esseen theorem with constant 42](../../central-limit-theorems/berry-esseen-theorem/berry-esseen-bound/berry-esseen-explicit.md)

## Sources

- K. Singh, "On the asymptotic accuracy of Efron's bootstrap", *The Annals of Statistics*, 1981, Theorem 1, <https://doi.org/10.1214/aos/1176345636>.
- P. Hall, "The Bootstrap and Edgeworth Expansion", *Springer*, 1992, Section 3.3, <https://doi.org/10.1007/978-1-4612-4384-7>.
