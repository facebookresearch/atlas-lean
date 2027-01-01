# Hodges–Lehmann efficiency bound for the Wilcoxon test

Against shift alternatives, the Wilcoxon–Mann–Whitney test is never much worse than the two-sample $t$-test: its Pitman efficiency $12\sigma^2(\int f^2)^2$ is at least $108/125 = 0.864$, while it can be arbitrarily better for heavy tails.

**Theorem (Hodges–Lehmann).** Let $f$ be a probability density on $\mathbb{R}$ with finite variance $\sigma^2$ and $\int f^2 < \infty$, and consider two independent samples $X_1, \dots, X_m \sim f$ and $Y_1, \dots, Y_n \sim f(\cdot - \Delta)$ with $m/(m+n) \to \lambda \in (0,1)$, for testing $\Delta = 0$ against $\Delta > 0$. The Pitman asymptotic relative efficiency of the Wilcoxon–Mann–Whitney test with respect to the two-sample $t$-test is

$$
\operatorname{ARE}(f) = 12\, \sigma^2 \Bigl( \int_{\mathbb{R}} f(x)^2\, dx \Bigr)^2 ,
$$

and over all such densities

$$
\inf_f \operatorname{ARE}(f) = \frac{108}{125} = 0.864,
$$

attained by the parabolic density $f(x) = \frac{3}{20\sqrt{5}}(5 - x^2)$ on $|x| \le \sqrt{5}$ (up to location and scale). At the normal density $\operatorname{ARE} = 3/\pi$, and $\sup_f \operatorname{ARE}(f) = \infty$.

## Expansion

The node needs the efficacies of both tests: for the $t$-test, $e = 1/\sigma$ (times a design factor) from the central limit theorem and Slutsky; for the Mann–Whitney statistic, let $N=m+n$ and $U=\sum_{i,j}\mathbf{1}\{X_i>Y_j\}$. The projection gives a centred normal limit with variance $1/12$ for $\sqrt{mn/N}\,(1-U/(mn)-1/2)$ under the null. The mean of $1-U/(mn)$ has derivative $\int f^2$ at shift zero. The Pitman–Noether theorem then gives the ratio. The extremal problem, minimizing $\sigma^2 (\int f^2)^2$ subject to $\int f = 1$, is a scale-invariant variational problem solved by a Lagrangian argument (calculus of variations with a positivity constraint), yielding the truncated parabola.

## Depends on

- [Mann–Whitney U statistic](../../hypothesis-testing/rank-and-permutation-tests/mann-whitney-statistic-and-roc-area/mann-whitney-u.md)
- [Pitman–Noether theorem on asymptotic relative efficiency](pitman-noether-asymptotic-relative-efficiency.md)

## Proof depends on

- [Mann–Whitney U statistic](../../hypothesis-testing/rank-and-permutation-tests/mann-whitney-statistic-and-roc-area/mann-whitney-u.md)
- [Pitman–Noether theorem on asymptotic relative efficiency](pitman-noether-asymptotic-relative-efficiency.md)

## Sources

- J. L. Hodges and E. L. Lehmann, "The efficiency of some nonparametric competitors of the t-test", *The Annals of Mathematical Statistics*, 1956, Section 3, <https://doi.org/10.1214/aoms/1177728261>.
