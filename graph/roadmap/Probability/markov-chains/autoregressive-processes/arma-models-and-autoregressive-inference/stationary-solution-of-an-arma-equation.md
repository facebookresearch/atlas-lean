# Stationary solution of a scalar ARMA equation

On a probability space, let $(Z_t)_{t\in\mathbb Z}$ be real white noise: the variables are centered, have the same finite variance $\sigma^2>0$, and are uncorrelated at distinct times. For nonnegative integers $p,q$ and real coefficients, set

$$
\phi(z)=1-\sum_{k=1}^{p}\phi_k z^k,\qquad
\theta(z)=1+\sum_{k=1}^{q}\theta_k z^k.
$$

Take the two polynomials to have no common complex zero. A **stationary solution** of the scalar ARMA equation driven by $Z$ is a real weakly stationary sequence $(X_t)_{t\in\mathbb Z}$ on the same space satisfying, for each $t$,

$$
X_t-\sum_{k=1}^{p}\phi_k X_{t-k}=Z_t+\sum_{k=1}^{q}\theta_k Z_{t-k}
$$

in $L^2$. Stationarity here means finite second moments, a constant mean and covariance depending only on the time lag. With the backward shift $(BY)_t=Y_{t-1}$ on sequences $Y$, the equation reads $\phi(B)X_t=\theta(B)Z_t$. A sum of length zero is zero.

## Depends on

- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md) for means and covariances.
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

None; this is a definition.

## Sources

- Aditya Guntuboyina, [*Statistics 153 (Time Series): Lecture Five*](https://www.stat.berkeley.edu/~aditya/Site/Statistics_153;_Spring_2012_files/Spring2012Statistics153LectureFive.pdf), UC Berkeley, 31 January 2012, Definition 2.2, p. 2, and §3.1, (1), p. 4, for weak stationarity and white noise.
- Aditya Guntuboyina, [*Statistics 153 (Time Series): Lecture Seven*](https://www.stat.berkeley.edu/~aditya/Site/Statistics_153;_Spring_2012_files/Spring2012Statistics153LectureSeven.pdf), UC Berkeley, 7 February 2012, p. 2 for the backward shift and §3, Definition 3.1 and (1), pp. 3–4, for the stationary equation, coefficient signs, zero orders and no common roots.
