# Bias of the Good–Turing estimate of the missing mass

Draw an i.i.d. sample of size $N \ge 1$ from a distribution $(p_s)$ on a countable set of species, let $n_r(N)$ be the number of species seen exactly $r$ times, and let $M_0(N) = \sum_s p_s \mathbf 1\{s \text{ unseen}\}$ be the missing mass. The Good–Turing estimate of the missing mass is $n_1(N)/N$, and its bias satisfies

$$0 \le E\Bigl[\frac{n_1(N)}{N}\Bigr] - E[M_0(N)] = \sum_s p_s^2 (1 - p_s)^{N-1} \le \frac1N$$

The bias compares two expectations at the **same sample size**. For the finite-species identities relating samples of sizes $N$ and $N+1$, see [the missing mass](good-turing/expect-missing-mass.md) and [the mass of species seen $r$ times](good-turing/expect-mass-seen.md).

## Depends on

- [Missing mass on a countable set of species](countable-missing-mass.md)
- [Occupancy counts on a countable set of species](countable-occupancy-counts.md)
- [Expectation as a real-valued integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Expected missing mass and singleton count](missing-mass-and-singleton-expectations.md)
- [Upper bound on the Good–Turing singleton factor](good-turing-singleton-factor-bound.md)

## Sources

- S. Bubeck, D. Ernst and A. Garivier, [*Optimal Discovery with Probabilistic Expert Advice: Finite Time Analysis and Macroscopic Optimality*](https://www.jmlr.org/papers/volume14/bubeck13a/bubeck13a.pdf), *Journal of Machine Learning Research* 14 (2013), 601–623, §2.1, pp. 604–605. Take the set of interest to be the whole alphabet. The first display in the proof of Proposition 1 gives the sum and both bounds, with the difference taken in the opposite order.
- A. Ben-Hamou, S. Boucheron and M. I. Ohannessian, [*Concentration inequalities in the infinite urn scheme for occupancy counts and the missing mass, with applications*](https://arxiv.org/pdf/1412.8652v3), *Bernoulli* 23 (2017), 249–287, §1, electronic reprint p. 3 (estimator and attribution to Good and Turing), and §5.2, p. 21, (5.1) (bias in terms of the expected mass of singletons).
- N. Rajaraman, A. Thangaraj and A. T. Suresh, [*Minimax Risk for Missing Mass Estimation*](https://arxiv.org/pdf/1705.05006v1), arXiv:1705.05006v1 (2017), §I, p. 1, (1) and §I.A, (2) (the upper bound only); §II, p. 3, (9) (expected singleton fraction).
- D. McAllester and R. E. Schapire, [*On the Convergence Rate of Good-Turing Estimators*](https://www.schapire.net/papers/good-turing.pdf), journal submission draft of 17 May 2001, §2, pp. 3–4, Theorem 1 at $k=0$ and Corollary 2 (bias identity in terms of singleton mass and absolute bias bound).
