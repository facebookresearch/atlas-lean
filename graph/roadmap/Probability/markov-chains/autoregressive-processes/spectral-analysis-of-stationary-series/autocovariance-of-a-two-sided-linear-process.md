# Mean and autocovariance of a two-sided linear process

Let $(Z_t)_{t\in\mathbb Z}$ be pairwise uncorrelated real random variables with mean zero and common finite variance $\sigma^2$. Fix $\mu\in\mathbb R$ and real coefficients $(\psi_j)_{j\in\mathbb Z}$ with $\sum_j |\psi_j|<\infty$. For each $t\in\mathbb Z$ the limit

$$
X_t=\lim_{m\to\infty}\left(\mu+\sum_{j=-m}^m \psi_j Z_{t-j}\right)
$$

exists in mean square. The process is weakly stationary: for all $t,h\in\mathbb Z$,

$$
\mathbb E X_t=\mu,\qquad
\operatorname{Cov}(X_{t+h},X_t)=\sigma^2\sum_{j\in\mathbb Z}\psi_{j+h}\psi_j.
$$

## Depends on

None.

## Proof depends on

- [Continuity of the second moment pairing in $L^2$](../../../distributions/continuous/gaussian-and-log-normal-laws/closure-of-gaussian-laws-under-l-limits/tendsto-integral-mul-of-tendsto-e-lp-nor.md)

## Sources

- P. Bartlett, [*Introduction to Time Series Analysis. Lecture 2*](https://www.stat.berkeley.edu/~bartlett/courses/153-fall2010/lectures/2.pdf), Stat 153, University of California, Berkeley, Fall 2010, slides 5, 7 and 16–17 (white noise, stationarity and the moment formulas).
- P. Bartlett, [*Introduction to Time Series Analysis. Lecture 4*](https://www.stat.berkeley.edu/~bartlett/courses/153-fall2010/lectures/4.pdf), Stat 153, University of California, Berkeley, Fall 2010, slides 26–27 and 29–30 (mean-square convergence).
