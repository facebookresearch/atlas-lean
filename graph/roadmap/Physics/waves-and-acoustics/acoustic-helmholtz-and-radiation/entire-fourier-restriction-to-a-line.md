# Entire extension of a compactly supported source's Fourier transform along a line

Let $g\colon\mathbb R^3\to\mathbb C$ be Lebesgue integrable and zero
almost everywhere outside $|y|\le R$ for some $R>0$. Fix a unit
vector $\theta\in\mathbb R^3$. With
$\widehat g(\xi)=\int_{\mathbb R^3}e^{-iy\cdot\xi}g(y)\,dy$ for real
$\xi\in\mathbb R^3$, the function $t\mapsto\widehat g(t\theta)$ on
$\mathbb R$ extends to the entire function

$$
F_\theta(z)=\int_{\mathbb R^3}e^{-iz(y\cdot\theta)}g(y)\,dy
\qquad(z\in\mathbb C).
$$

At every $z\in\mathbb C$,

$$
F_\theta'(z)=\int_{\mathbb R^3} -i(y\cdot\theta)e^{-iz(y\cdot\theta)}g(y)\,dy,
\qquad
|F_\theta(z)|\le e^{R|\operatorname{Im}z|}\int_{\mathbb R^3}|g(y)|\,dy.
$$

## Depends on

- [Angular Fourier integral](../../../Analysis/harmonic-analysis/fourier-transform/restriction-and-smoothing/fourier-eq-integral.md)
- [Integrability](../../../MeasureTheory/integration/bochner-integration-and-integrability/bochner-integrability/an-integrable-function.md)
- [Derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md) over the complex numbers

## Proof depends on

- [Differentiation under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Derivative of the complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Modulus of the complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md)
- [Norm of an integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)

## Expansion

Check domination on a complex neighbourhood of each point, both for
the integrand and for its complex derivative. The only regularity
assumption on the compactly supported source is integrability.

## Sources

- The form given here and its proof are derived here.
