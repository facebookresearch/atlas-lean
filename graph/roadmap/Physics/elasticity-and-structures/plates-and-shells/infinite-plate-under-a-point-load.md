# A point load on an infinite plate with local elastic support

Let $D,k,P>0$ denote the constant bending rigidity, support modulus and downward force. On $\mathbb R^2$ take downward displacement $w$ as positive, so the upward reaction per unit area is $kw$. Assume the linear plate equation

$$
D\Delta^2 w+kw=P\delta_0,\qquad \lim_{|x|\to\infty}w(x)=0,
$$

where $\Delta=\partial_1^2+\partial_2^2$ and $\delta_0$ is unit point mass at the origin. The equation means that every Schwartz test function $\phi$ satisfies

$$
\int_{\mathbb R^2} w(x)\bigl(D\Delta^2\phi(x)+k\phi(x)\bigr)\,dx=P\phi(0).
$$

There is exactly one continuous real solution with this decay. Its value at the load is

$$
w(0)=\frac{P}{8\sqrt{Dk}}.
$$

## Depends on

- [Schwartz test functions](../../../Analysis/distributions/tempered-distributions/definitions-and-examples/schwartz-space.md)
- [Delta distribution](../../../Analysis/distributions/tempered-distributions/definitions-and-examples/delta-distribution.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Planar polar integration](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/integration-in-planar-polar-coordinates/nonnegative-polar-integration-on-the-complex-plane.md)
- [Riemann–Lebesgue lemma](../../../Analysis/function-spaces/fourier-sobolev-spaces/riemann-lebesgue-on-euclidean-space.md)
- [Fourier transform of mixed partials](../../../Analysis/harmonic-analysis/continuous-character-fourier-integrals/fourier-transform-of-schwartz-mixed-partials.md)
- [Monomial bounds for Fourier transforms](../../../Analysis/harmonic-analysis/continuous-character-fourier-integrals/monomial-bounds-for-fourier-transforms-of-schwartz-functions.md)
- [Almost-everywhere Fourier inversion](../../../Analysis/function-spaces/fourier-sobolev-spaces/almost-everywhere-fourier-inversion.md)
- [Uniqueness of the function defining a regular distribution](../../../Analysis/distributions/tempered-distributions/definitions-and-examples/regular-distribution-determines-function.md)

## Expansion

Check the load and support conventions against Case II and the zero contact radius in equation (14). Separate integrability of the Fourier multiplier from uniqueness in the decaying class.

## Sources

H. M. Westergaard, *Stresses in concrete pavements computed by theoretical analysis*, Public Roads 7 (April 1926), no. 2, pp. 25–35, p. 25, equation (1) and Case II, and p. 33, equations (14), (17) and (18).

The citation is for the pavement conventions. The result for the stated equations is derived here.
