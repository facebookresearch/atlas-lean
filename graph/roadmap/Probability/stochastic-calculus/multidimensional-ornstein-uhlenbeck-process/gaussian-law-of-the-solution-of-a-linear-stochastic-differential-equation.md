# Gaussian law of the solution of a linear stochastic differential equation

Let $A$, $B$, $w$ and $x_0$ be as in [Solution of a linear stochastic differential equation](solution-of-a-linear-stochastic-differential-equation.md): $A$ is a real $n \times n$ matrix, $B$ a real $n \times m$ matrix, $w$ a standard $m$-dimensional [Brownian motion](../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md) and $x_0$ a random vector in $\mathbb R^n$ that is [independent](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md) of $w$. Suppose moreover that $x_0$ has the [multivariate normal distribution](../../distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/multivariate-gaussian.md) $\mathcal N(m_0, P_0)$, where $m_0 \in \mathbb R^n$ and $P_0$ is a real symmetric $n \times n$ matrix with $v^{\mathsf T} P_0 v \ge 0$ for every $v \in \mathbb R^n$. The case $P_0 = 0$ is that of an initial value equal to $m_0$ almost surely. Let $x$ be a solution of

$$dx(t) = A x(t)\, dt + B\, dw(t), \qquad x(0) = x_0.$$

Then for every $t \ge 0$ the random vector $x(t)$ has law $\mathcal N(m(t), P(t))$, where

$$m(t) = e^{At} m_0, \qquad P(t) = e^{At} P_0\, e^{A^{\mathsf T} t} + \int_0^t e^{A(t-s)} B B^{\mathsf T} e^{A^{\mathsf T}(t-s)}\, ds.$$

Here $e^{At}$ is the [matrix exponential](../../../Analysis/complex-analysis/differential-equations-in-the-complex-domain/matrix-exponential.md), and the integral is taken entry by entry. At $t = 0$ the integral vanishes and the law is $\mathcal N(m_0, P_0)$.

## Depends on

- [Solution of a linear stochastic differential equation](solution-of-a-linear-stochastic-differential-equation.md)
- [Multidimensional Brownian motion](../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Independence of σ-fields, random variables and events](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Multivariate normal distribution](../../distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/multivariate-gaussian.md)
- [Exponential of a complex square matrix](../../../Analysis/complex-analysis/differential-equations-in-the-complex-domain/matrix-exponential.md)

## Proof depends on

- [Variation-of-constants formula for a linear stochastic differential equation](variation-of-constants-formula-for-a-linear-stochastic-differential-equation.md)
- [Itô integral process](../it-integral/ito-integral-2.md)
- [Wiener integrals of deterministic integrands are Gaussian](../it-integral/wiener-integrals-of-deterministic-integrands-are-gaussian.md)
- [Linear images of multivariate Gaussians](../../distributions/continuous/gaussian-and-log-normal-laws/gaussian-conditioning/map-to-euclidean-lin-multivariate-gaussi.md)
- [Sums of independent multivariate Gaussian vectors](../../distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/map-sum-multivariate-gaussian-of-i-indep.md)
- [Characteristic function of a sum of independent random vectors](../../characteristic-functions/independence-and-characteristic-functions/char-fun-map-add-eq-mul.md)
- [Eq multivariate Gaussian of char Fun eq](../../distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/eq-multivariate-gaussian-of-char-fun-eq.md)
- [Continuous linear maps commute with interval integrals](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/interval-integrals/continuous-linear-maps-commute-with-interval-integrals.md)

## Sources

- S. Särkkä and A. Solin, *Applied Stochastic Differential Equations*, IMS Textbooks, Cambridge University Press, 2019, <https://users.aalto.fi/ssarkka/pub/sde_book.pdf> (authors' copy of 3 May 2019), Section 6.1, equation (6.1) and the sentences around it, p. 77, and equation (6.5) and the sentence before it, p. 78: the solution of a linear equation whose initial value has law $\mathcal N(m_0, P_0)$ and is independent of the Brownian motion is Gaussian with the mean and covariance of (6.3)–(6.4); Section 6.2, equations (6.17), (6.19) and (6.20), p. 80: for constant matrices $F$ and $L$ these are $m(t) = \exp(F(t - t_0))\, m(t_0)$ and $P(t) = \exp(F(t - t_0))\, P(t_0) \exp(F(t - t_0))^{\mathsf T} + \int_{t_0}^t \exp(F(t - \tau))\, L Q L^{\mathsf T} \exp(F(t - \tau))^{\mathsf T}\, d\tau$. Here $F = A$, $L = B$, $t_0 = 0$, and the diffusion matrix $Q$ of the Brownian motion is the identity matrix.
