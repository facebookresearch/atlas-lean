# Uniform far field of a compactly supported Helmholtz source

Let $k>0$, $R>0$, and let $f\colon\mathbb R^3\to\mathbb C$ be Lebesgue
integrable and zero almost everywhere outside $|y|\le R$. Write
$\|f\|_1=\int_{\mathbb R^3}|f(y)|\,dy$. For $|x|>R$ use the
[outgoing potential](outgoing-helmholtz-volume-potential.md) and take
the angular Fourier convention

$$
u_k(x)=\int_{\mathbb R^3}\frac{e^{ik|x-y|}}{4\pi|x-y|}f(y)\,dy,\qquad
\widehat f(\xi)=\int_{\mathbb R^3} e^{-iy\cdot\xi}f(y)\,dy
\quad(\xi\in\mathbb R^3).
$$

For $r>2R$ the error on the unit sphere satisfies

$$
\sup_{|\theta|=1}
\left|r e^{-ikr}u_k(r\theta)-\frac{1}{4\pi}\widehat f(k\theta)\right|
\le \frac{2R+kR^2}{4\pi r}\,\|f\|_1.
$$

Thus for each fixed $k$ the far-field coefficient
$\lim_{r\to\infty}r e^{-ikr}u_k(r\theta)$ exists uniformly in direction
and equals $\widehat f(k\theta)/(4\pi)$. The field here is required
only outside the support ball.

## Depends on

- [Outgoing Helmholtz potential](outgoing-helmholtz-volume-potential.md) for the kernel and the smooth-source case
- [Angular Fourier integral](../../../Analysis/harmonic-analysis/fourier-transform/restriction-and-smoothing/fourier-eq-integral.md)
- [Unit sphere in three dimensions](../../../Analysis/harmonic-analysis/sphere-restriction-exponent/unit-sphere.md)
- [Integrability](../../../MeasureTheory/integration/bochner-integration-and-integrability/bochner-integrability/an-integrable-function.md)

## Proof depends on

- [Modulus of the complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md)
- [Derivative of the complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Norm of an integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)

## Expansion

Check the amplitude error and the phase error separately for every
$|y|\le R$ and $|\theta|=1$. Track the dependence on $k$ when passing
from the kernel estimate to the integral.

## Sources

- The form given here and its proof are derived here.
