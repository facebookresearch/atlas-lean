# Stationary heat field and its two renormalization constants

Use the torus $\mathbb T^3=(\mathbb R/(2\pi\mathbb Z))^3$ and the Fourier convention in which $e_k(x)=e^{\mathrm i k\cdot x}$ for $k\in\mathbb Z^3$ and $\Delta e_k=-|k|^2e_k$, where $\mathrm i^2=-1$ and $|k|$ is the Euclidean norm. Let $X$ be the real, centered stationary Gaussian heat field of Catellier–Chouk, with zero spatial mode and covariance of its nonzero Fourier coefficients

$$
\mathbb E\bigl[\widehat X_t(k)\widehat X_s(\ell)\bigr]=\mathbf 1_{k+\ell=0}\,\frac{e^{-|k|^2|t-s|}}{|k|^2},\qquad s,t\in\mathbb R.
$$

There is no complex conjugate on the left. Use the projected driving noise in this Fourier normalization: $\xi=(\partial_t-\Delta)X$ in the sense of distributions, with zero spatial mode. The field $X$ is stationary, not the convolution started at zero in (2)–(3). For a real smooth radial function $f$ of compact support on $\mathbb R^3$ with $f(0)=1$, let $M_\varepsilon$ be the spatial Fourier multiplier $f(\varepsilon k)$ and define the regularization by

$$
X_t^\varepsilon=\sum_{k\ne0} f(\varepsilon k)\widehat X_t(k)e_k.
$$

The two deterministic constants of Definition 4.2 are

$$
C_1^\varepsilon=\mathbb E\bigl[(X_t^\varepsilon(x))^2\bigr],
$$

$$
C_2^\varepsilon=2\sum_{k,\ell\in\mathbb Z^3\setminus\{0\}}
\frac{|f(\varepsilon k)|^2|f(\varepsilon\ell)|^2}{|k|^2|\ell|^2\bigl(|k|^2+|\ell|^2+|k+\ell|^2\bigr)}.
$$

The first is independent of $t$ and $x$. The second permits $k+\ell=0$.

## Depends on

- [Probability measure](../../../../foundations/probability-measures/is-probability-measure.md)
- [Isonormal Gaussian process](../../../../stochastic-calculus/stochastic-differential-equations/malliavin-calculus-and-rough-sdes/isonormal-gaussian-process-and-wiener-chaos.md)
- [Expected value of a random variable](../../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Heat semigroup and parabolic Schauder estimates](../parabolic-schauder-estimates-in-besov-spaces.md)

## Proof depends on

- [Wiener chaos, Wick powers and hypercontractivity](../../mild-and-variational-spdes/wiener-chaos-and-wick-powers-of-gaussian-fields.md)

## Expansion

Link the periodic stationary stochastic convolution on the nonzero Fourier modes, its covariance, and the two lattice-sum estimates used for the counterterms.

## Sources

- R. Catellier and K. Chouk, *Paracontrolled distributions and the 3-dimensional stochastic quantization equation*, Ann. Probab. 46 (2018), 2621–2679, [DOI](https://doi.org/10.1214/17-AOP1235); locators refer to the [24 April 2017 journal manuscript](https://www.e-publications.org/ims/submission/AOP/user/submissionFile/17619?confirm=020c7c2c): (2)–(3), p. 2 (the additive heat equation with zero initial data), §2.2, p. 7 (stationary covariance and variance subtraction), and §4, Definition 4.2, p. 24 (radial Fourier regularization and constants).
