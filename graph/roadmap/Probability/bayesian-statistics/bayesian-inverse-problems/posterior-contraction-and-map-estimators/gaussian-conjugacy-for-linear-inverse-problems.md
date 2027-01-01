# Gaussian conjugacy for linear inverse problems in Hilbert space

A Gaussian prior on a separable Hilbert space observed through a bounded linear map into finitely many coordinates with independent nondegenerate Gaussian noise gives a Gaussian posterior with explicit Kalman-type mean and covariance.

**Theorem (Mandelbaum; Lehtinen–Päivärinta–Somersalo).** Let $H$ be a separable Hilbert space, $\mu_0=N(m,C)$ a Gaussian measure on $H$ with trace-class covariance $C$, $A:H\to\mathbb{R}^k$ a bounded linear map, and $\Gamma$ a positive definite $k\times k$ matrix. Let $u\sim\mu_0$ and $y=Au+\eta$ with $\eta\sim N(0,\Gamma)$ independent of $u$. Then a regular conditional distribution of $u$ given $y$ is the Gaussian measure $N(m_y,C_y)$ on $H$ with

$$
m_y=m+CA^*(ACA^*+\Gamma)^{-1}(y-Am),\qquad C_y=C-CA^*(ACA^*+\Gamma)^{-1}AC .
$$

When $H=\mathbb{R}^d$ this is the finite-dimensional Gaussian conditioning formula already in the graph; the content here is that the unknown lives in an infinite-dimensional Hilbert space. For infinite-dimensional data the regression operator $CA^*(ACA^*+\Gamma)^{-1}$ is in general unbounded and can require a measurable extension to a linear domain of full measure under the law of the data (Mandelbaum); that extension is not claimed here. $ACA^*+\Gamma$ is positive definite because $\Gamma$ is, and $C_y$ is trace class and does not depend on $y$.

## Expansion

Show that $(u,y)$ is jointly Gaussian on $H\times\mathbb{R}^k$ with cross-covariance $CA^*$. Define $\tilde u=u-CA^*(ACA^*+\Gamma)^{-1}(y-Am)$ and check, by computing covariances of the finite-dimensional linear functionals $\langle\tilde u,e\rangle$ and $y$, that $\tilde u$ is independent of $y$; since $H$ is separable, Gaussian laws are determined by these functionals. Conclude that the conditional law of $u$ given $y$ is the law of $\tilde u$ shifted by the affine function of $y$, identify its covariance $C_y$, and verify the regular-conditional-distribution property.

## Depends on

- [Bayes' theorem for a linear-Gaussian observation](../../../distributions/continuous/gaussian-and-log-normal-laws/gaussian-conditioning/cond-distrib-linear-add-of-indep-fun.md)
- [Posterior measure of a potential](../posterior.md)

## Proof depends on

- [Bayes' theorem for a linear-Gaussian observation](../../../distributions/continuous/gaussian-and-log-normal-laws/gaussian-conditioning/cond-distrib-linear-add-of-indep-fun.md)
- [Posterior measure of a potential](../posterior.md)
- [Karhunen–Loève expansion of a Gaussian random series](../../karhunen-loeve-expansion-of-a-gaussian-random-series.md)

## Sources

- A. Mandelbaum, *Linear estimators and measurable linear transformations on a Hilbert space*, Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete 65 (1984), 385–397, <https://doi.org/10.1007/BF00533743>.
- M. S. Lehtinen, L. Päivärinta and E. Somersalo, *Linear inverse problems for generalised random variables*, Inverse Problems 5(4) (1989), 599–612, <https://doi.org/10.1088/0266-5611/5/4/011>.
