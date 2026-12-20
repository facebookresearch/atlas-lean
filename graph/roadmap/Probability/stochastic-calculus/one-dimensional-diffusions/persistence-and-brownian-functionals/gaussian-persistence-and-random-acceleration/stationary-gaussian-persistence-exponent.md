# Persistence probability and persistence exponent of Gaussian processes

The persistence probability of a continuous centered stationary Gaussian process measures the likelihood that it remains nonpositive throughout $[0, T]$, and its exponential decay rate defines the persistence exponent $\theta$.

Let $(X_t)_{t \ge 0}$ be a real-valued, centered, continuous-path stationary Gaussian process on a probability space $(\Omega, \mathcal{F}, \mathbb{P})$ with unit variance $\mathbb{E}[X_t^2] = 1$ and autocorrelation function $C(t) = \mathbb{E}[X_0 X_t]$ ($t \ge 0$). For each $T > 0$, the **persistence (survival) probability** on $[0, T]$ is

$$
P_X(T) = \mathbb{P}\!\left(\sup_{0 \le t \le T} X_t \le 0\right) = \mathbb{P}\!\left(\inf_{0 \le t \le T} X_t \ge 0\right),
$$

the equality holding by symmetry $X \stackrel{d}{=} -X$. Whenever the limit

$$
\theta = -\lim_{T \to \infty} \frac{1}{T} \ln P_X(T) \in [0, \infty]
$$

exists, $\theta$ is called the **persistence exponent** of $X$.

## Depends on

- [Closure of Gaussian processes under $L^2$ limits](../../../../distributions/continuous/gaussian-and-log-normal-laws/closure-of-gaussian-laws-under-l-limits/of-tendsto-e-lp-norm-2.md)

## Proof depends on

- [Closure of Gaussian processes under $L^2$ limits](../../../../distributions/continuous/gaussian-and-log-normal-laws/closure-of-gaussian-laws-under-l-limits/of-tendsto-e-lp-norm-2.md)

## Sources

- A. J. Bray, S. N. Majumdar, and G. Schehr, *Persistence and first-passage properties in nonequilibrium systems*, Adv. Phys. 62(3) (2013), 225–361, Section 2, [Taylor & Francis](https://doi.org/10.1080/00018732.2013.803819).
- F. Aurzada and T. Simon, *Persistence probabilities and exponents*, in *Lévy Matters V*, Lecture Notes in Mathematics 2149, Springer (2015), 183–224, Section 2, [Springer](https://doi.org/10.1007/978-3-319-23138-9_3).
