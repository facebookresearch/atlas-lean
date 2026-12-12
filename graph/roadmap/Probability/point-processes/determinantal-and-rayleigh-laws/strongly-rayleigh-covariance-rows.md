# Covariance row sums of strongly Rayleigh laws

Let $X = (X_1, \dots, X_n)$, with $n\ge 1$, be a random vector with values in $\{0,1\}^n$ whose law is [strongly Rayleigh](binary-law-generating-models.md), that is, whose generating polynomial $\sum_{x\in\{0,1\}^n}\mathbb{P}(X=x)\prod_{i:x_i=1}z_i$ is real stable. Then every row of the covariance matrix of $X$ has a nonnegative sum:

$$
\sum_{j=1}^{n} \operatorname{Cov}(X_i, X_j) \ge 0 \qquad (1 \le i \le n).
$$

Let $(X_i)_{i \ge 1}$ be a sequence of $\{0,1\}$-valued random variables such that $(X_1, \dots, X_n)$ is strongly Rayleigh for every $n \ge 1$. Then the covariance series for each $i\ge 1$ is absolutely convergent, its signed sum is nonnegative, and

$$
\sum_{j=1}^{\infty} \bigl\lvert \operatorname{Cov}(X_i, X_j) \bigr\rvert \le 2 \operatorname{Var}(X_i) \le \frac{1}{2} .
$$

Both statements cover every index $i$, including a coordinate that is almost surely constant. For a sequence, the covariance and variance are taken under the corresponding two-coordinate and one-coordinate marginal laws.

## Depends on

- [Strongly Rayleigh generating polynomials and determinantal cylinder laws](binary-law-generating-models.md)
- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Real stable polynomials](../../../Algebra/zeros-of-polynomials/stable-polynomials/is-real-stable.md)
- [Covariance under a finite weight](../../moments/finite-probability-moments-least-squares-and-mod/covariance.md)
- [Variance under a finite weight](../../moments/finite-probability-moments-least-squares-and-mod/variance.md)
- [Sum over a finite set](../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Convergence of a series in order](../../../Analysis/sequences-and-series/convergence/riemann-rearrangement-theorem/ordered-has-sum.md)

## Proof depends on

- [Conditional covering for finite strongly Rayleigh laws](strongly-rayleigh-conditional-covering.md)
- [Negative dependence and Poisson-binomial counts under strongly Rayleigh measures](../../../ComputerScience/approximation-algorithms/metric-k-center-steiner-tree-and-tsp/max-entropy-metric-tsp/strongly-rayleigh-negative-dependence.md)

## Remarks

For bounds after exponential tilting, see [Finite strongly Rayleigh response and a uniform Lipschitz bound](finite-strongly-rayleigh-response-bounds.md). Its accompanying preprint credits the covariance-row estimate to Alishahi, Barzegar and Zamani, following Ghosh, Liggett and Pemantle (§6, p. 15).

## Sources

- K. Alishahi, M. Barzegar and M. Zamani, "On tail triviality of negatively dependent stochastic processes", *Ann. Probab.* 51(4) (2023), 1548–1558, <https://doi.org/10.1214/23-AOP1626>; read in arXiv:2203.03935v2: §2.2, Lemma 2.5 (nonnegative row sums for a strongly Rayleigh vector), the paragraph following it, and inequality (1), p. 4 (nonnegative row sum and absolute summability for strongly Rayleigh sequences).
- S. Ghosh, T. M. Liggett and R. Pemantle, "Multivariate CLT follows from strong Rayleigh property", in *2017 Proceedings of the Fourteenth Workshop on Analytic Algorithmics and Combinatorics (ANALCO)*, SIAM (2017), 139–147, <https://doi.org/10.1137/1.9781611974775.14>; read in arXiv:1607.03036v1: Lemma 3.2, p. 7, that the covariance matrix of a random integer vector with real stable generating function has nonnegative row and column sums.
