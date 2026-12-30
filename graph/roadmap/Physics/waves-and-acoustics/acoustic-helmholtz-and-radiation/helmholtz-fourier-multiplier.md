# Fourier multiplier of the Helmholtz operator on test functions

Let $\psi\in C_c^\infty(\mathbb R^3;\mathbb C)$ be a smooth compactly
supported function and let $k>0$. Write $L_k=\Delta+k^2$ with
$\Delta=\sum_{j=1}^3\partial_j^2$. For the angular Fourier transform
$\widehat\psi(\xi)=\int_{\mathbb R^3}e^{-iy\cdot\xi}\psi(y)\,dy$,

$$
\widehat{L_k\psi}(\xi)=(k^2-|\xi|^2)\widehat\psi(\xi)
\qquad(\xi\in\mathbb R^3).
$$

For a finite set $S\subseteq(0,\infty)$ let $P_S$ be the composition of
the $L_k$ for $k\in S$ in any order. Then $P_S\psi$ is smooth, its closed
support is contained in that of $\psi$, and

$$
\widehat{P_S\psi}(\xi)=
\left(\prod_{k\in S}(k^2-|\xi|^2)\right)\widehat\psi(\xi)
\qquad(\xi\in\mathbb R^3).
$$

For $S=\varnothing$, $P_S$ is the identity and the product is one.

## Depends on

- [Test functions on an open set](../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md) for the real and imaginary parts
- [Laplacian as a sum of second derivatives](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/laplacian-as-a-sum-of-second-derivatives/an-orthonormal-basis-trace-formula.md)
- [Angular Fourier integral](../../../Analysis/harmonic-analysis/fourier-transform/restriction-and-smoothing/fourier-eq-integral.md)

## Proof depends on

- [Continuity and compact support give integrability](../../../MeasureTheory/integration/bochner-integration-and-integrability/integrability-of-compactly-supported-continuous/continuity-and-compact-support-give-integrabilit.md)
- [Product integral as an iterated integral](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md)
- [The interval integral of the product rule](../../../Analysis/real-functions/integration/integration-of-the-derivative-of-a-product/the-interval-integral-of-the-product-rule.md)
- [Derivative of the complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)

## Expansion

Check the sign after two integrations by parts in each coordinate.
For a finite composition, check that every intermediate source is a
test function supported in the original closed support.

## Sources

- The form given here and its proof are derived here.
