# Gaussian shell bound for a spherical exponential average

Let $M\ge 1$ be an integer. Write $\nu_M$ for standard Gaussian probability measure on $\mathbb R^M$ and $\lambda_M$ for normalized surface measure on $S_M=\{\varepsilon\in\mathbb R^M:\|\varepsilon\|=\sqrt M\}$, uniform on $\{-1,1\}$ when $M=1$. For $\delta>0$ put

$$
A_\delta=\{\varepsilon\in\mathbb R^M:M\le\|\varepsilon\|^2\le M(1+\delta)\}.
$$

**Chen, Lemma 2.2, (2.10).** For every $z\in\mathbb R^M$,

$$
\int_{A_\delta}e^{\varepsilon\cdot z}\,d\nu_M(\varepsilon)
\ \ge\ \nu_M(A_\delta)\int_{S_M}e^{\varepsilon\cdot z}\,d\lambda_M(\varepsilon).
$$

## Depends on

- [Multivariate normal distribution](../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/multivariate-gaussian.md): the standard law $\nu_M$.
- [Surface measure of the unit sphere as a cone measure](../../../MeasureTheory/haar-measure/surface-measure-of-the-unit-sphere-as-a-cone-measure.md): surface measure in dimensions $M\ge 2$.

## Proof depends on

- [Total mass of the sphere measure of a Haar measure](../../../MeasureTheory/haar-measure/total-mass-of-the-sphere-measure-of-a-haar-measure.md): normalization of the angular measure.

## Expansion

The remaining inputs are the polar decomposition of the standard Gaussian law and monotonicity of the spherical exponential average in the radius.

## Sources

- W.-K. Chen, "The Aizenman–Sims–Starr scheme and Parisi formula for mixed $p$-spin spherical models", *Electronic Journal of Probability* 18 (2013), no. 94, 1–14, [doi:10.1214/EJP.v18-2580](https://doi.org/10.1214/EJP.v18-2580): §2, Lemma 2.2, (2.10).
