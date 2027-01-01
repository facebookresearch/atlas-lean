# Expected missing mass and singleton count

Draw $N$ independent observations from a common distribution on a countable set $S$ of species, where $N\ge 1$ is an integer. Write $p_s$ for the probability of species $s$, so $p_s\ge 0$ and $\sum_{s\in S}p_s=1$. Let $M_0(N)$ be the total probability of the species absent from the sample and $n_1(N)$ the number of species that occur exactly once. Taking expectations over samples of this same size gives

$$
\begin{aligned}
\mathbb E[M_0(N)] &= \sum_{s\in S}p_s(1-p_s)^N,\\
\mathbb E[n_1(N)] &= N\sum_{s\in S}p_s(1-p_s)^{N-1}.
\end{aligned}
$$

For $N=1$ the zeroth power in the second sum is one, including when $p_s=1$.

## Depends on

- [Missing mass on a countable set of species](countable-missing-mass.md)
- [Occupancy counts on a countable set of species](countable-occupancy-counts.md)
- [Expectation as a real-valued integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Measurable functions of independent random variables are independent](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-comp.md)
- [Binomial distribution of a sum of i.i.d. Bernoulli variables](../../distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/poisson-binomial-distribution/poisson-binomial-law/bernoulli-sum-pmf-iid.md)
- [Integrating a countable sum of nonnegative functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/nonnegative-series.md)
- [Integral of a constant on a set](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md)

## Sources

- A. Ben-Hamou, S. Boucheron and M. I. Ohannessian, [*Concentration inequalities in the infinite urn scheme for occupancy counts and the missing mass, with applications*](https://arxiv.org/pdf/1412.8652v3), *Bernoulli* 23 (2017), 249–287, §1, electronic reprint pp. 2–3. In the fixed-size column of the expectation formulas on p. 3, take $r=0$ in $\mathbb E M_{n,r}$ and $r=1$ in $\mathbb E K_{n,r}$.
