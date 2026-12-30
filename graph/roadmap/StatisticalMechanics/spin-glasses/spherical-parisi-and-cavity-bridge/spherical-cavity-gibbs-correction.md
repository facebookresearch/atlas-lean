# Gaussian correction for the spherical cavity Gibbs measure

Fix a positive integer $M$ and a mixture $\xi(x)=\sum_{p\ge 1}\beta_p^2x^p$ with $\beta_p\ge 0$ and $\sum_{p\ge 1}2^p\beta_p^2<\infty$. Use the [spherical Hamiltonians and cavity fields](spherical-cavity-fields.md) on the sphere $S_N$ of radius $\sqrt N$, with normalized surface measure $\lambda_N$. Write $Z_N$ for the partition function of $H_N$ and $\langle\cdot\rangle_{M,N}$ for the Gibbs average of $H_{M,N}$.

Let $y$ be the independent centered Gaussian field with covariance $R\xi'(R)-\xi(R)$ at $\sigma,\tau\in S_N$, where $R=\sigma\cdot\tau/N$. Take expectations over the couplings and the field.

**Chen, Lemma 2.3, (2.12).**

$$
\lim_{N\to\infty}\left(
\mathbb E\log\frac{Z_N}{\int_{S_N}e^{H_{M,N}(\sigma)}\,d\lambda_N(\sigma)}
-\mathbb E\log\left\langle e^{\sqrt M\,y(\sigma)}\right\rangle_{M,N}
\right)=0.
$$

## Depends on

- [Gibbs measure and cavity fields for the spherical mixed p-spin model](spherical-cavity-fields.md): the two normalizations of the Hamiltonian and the field $y$.

## Proof depends on

- [Gaussian integration by parts and spin-glass interpolation derivative](../interpolation-and-cavity-methods/gaussian-integration-by-parts-and-sk-interpolation.md): the finite configuration formula.

## Expansion

The comparison needs Gaussian interpolation for log partition functions on $S_N$ and a uniform covariance error estimate for fixed $M$.

## Sources

- W.-K. Chen, "The Aizenman–Sims–Starr scheme and Parisi formula for mixed $p$-spin spherical models", *Electronic Journal of Probability* 18 (2013), no. 94, 1–14, [doi:10.1214/EJP.v18-2580](https://doi.org/10.1214/EJP.v18-2580): §2, Lemma 2.3, (2.12).
