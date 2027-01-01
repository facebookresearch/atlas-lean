# Slicing spherical measure along one coordinate

For an integer $n\ge 1$ let $S^{n-1}=\{x\in\mathbb R^n:\|x\|=1\}$ be the Euclidean unit sphere, let $\operatorname{vol}$ be Lebesgue measure on $\mathbb R^n$, and put $v_n=\operatorname{vol}\{x\in\mathbb R^n:\|x\|<1\}$. Let $\sigma_n$ be the probability measure on the Borel sets of $S^{n-1}$ given by

$$
\sigma_n(B)=\frac{\operatorname{vol}\{rx:0<r<1,\ x\in B\}}{v_n}.
$$

The measure $\sigma_1$ gives each point of $S^0=\{-1,1\}$ the mass $1/2$.

Let $d\ge 2$ and $1\le i\le d$. For $-1<t<1$ and $u\in S^{d-2}$ let $p_i(t,u)$ be the point of $S^{d-1}$ whose $i$-th coordinate is $t$ and whose other coordinates, in order, form the vector $\sqrt{1-t^2}\,u$. For every nonnegative measurable function $f$ on $S^{d-1}$,

$$
\int_{S^{d-1}}f\,d\sigma_d
=c_d\int_{-1}^{1}(1-t^2)^{(d-3)/2}\int_{S^{d-2}}f\bigl(p_i(t,u)\bigr)\,d\sigma_{d-1}(u)\,dt,
\qquad c_d=\frac{(d-1)\,v_{d-1}}{d\,v_d}.
$$

Equivalently, if a random point $X$ has law $\sigma_d$, then its coordinate $X_i$ has density $c_d(1-t^2)^{(d-3)/2}$ on $(-1,1)$, the direction $(X_j)_{j\ne i}/\sqrt{1-X_i^2}$ of the other coordinates, defined with probability one, has law $\sigma_{d-1}$, and the two are independent. For $d=2$ this direction is the sign of the other coordinate.

## Depends on

- [Total mass of the sphere measure of a Haar measure](total-mass-of-the-sphere-measure-of-a-haar-measure.md): the sphere measure of Lebesgue measure, which is $n\,v_n\,\sigma_n$ on $S^{n-1}$.
- [Measurable function](../measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md): measurability for the Borel sets of the sphere.
- [Lower Lebesgue integral](../integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md): integrals of nonnegative functions.
- [Independent random variables](../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [Polar coordinates for additive Haar measure](../../Analysis/harmonic-analysis/real-variable-methods/polar-coordinates-for-additive-haar-measure.md)
- [Tonelli's theorem for iterated integrals](../integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Changing variables for a nonnegative integrand](../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/the-jacobian-change-of-variables-formula/changing-variables-for-a-nonnegative-integrand.md)

## Sources

- W.-K. Chen, "The Aizenman–Sims–Starr scheme and Parisi formula for mixed $p$-spin spherical models", *Electronic Journal of Probability* 18 (2013), no. 94, 1–14, [arXiv:1204.5115v1](https://arxiv.org/abs/1204.5115v1): §2, the display in the proof of Lemma 3, p. 8, for the last coordinate on the sphere of radius $\sqrt d$. Page and lemma numbers refer to the arXiv version, which is the one read.
