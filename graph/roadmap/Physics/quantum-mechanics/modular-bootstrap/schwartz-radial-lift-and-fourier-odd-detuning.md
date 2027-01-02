# Schwartz radial lift and Fourier-odd detuning

Let $c\ge 40$ and $c'=c-1$. For the site count $N$ on the right slit, let $\chi_n$ be the
site with $c'N(\chi_n)=n-1/4$ for each integer $n\ge 2$. Put $\epsilon_n=(\chi_{n+1}-\chi_n)/4$.
For $|\operatorname{Im} b| < 5/8$, write
$T_\zeta(b)=\tanh(\pi(b-\zeta)/2)\tanh(\pi(b+\zeta)/2)$ and set

$$
B(b)=T_{\chi_2}(b)\prod_{n=3}^{\infty}
\bigl(T_{\chi_n+i\epsilon_n}(b)T_{\chi_n-i\epsilon_n}(b)\bigr),
\qquad h_0(b)=\frac{B(b)}{\cosh^2(\pi b/2)}.
$$

On the closed strip $|\operatorname{Im} b|\le 1/2$ one has

$$
|h_0(b)|\le 4\exp(-\pi|\operatorname{Re} b|).
$$

For real $b$ use the variable $t=c'b^2/3$. Write $H(t)=h_0(\sqrt{3t/c'})$ for $t\ge 0$.
The radial function $x\mapsto H(\|x\|^2/2)$ belongs to the Schwartz space on $\mathbb R^2$.
For the planar radial Fourier transform, in the normalization

$$
\widehat H(s)=2\pi\int_0^\infty H(t)J_0(4\pi\sqrt{st})\,dt\qquad(s\ge 0),
$$

where $J_0$ is the Bessel function of order zero, both $H$ and $\widehat H$ are integrable
on $(0,\infty)$ with respect to Lebesgue measure. On $[0,\infty)$ they satisfy

$$
\widehat{\widehat H}=H,\qquad
\widehat g=-g\quad\text{for }g=\frac{H-\widehat H}{2}.
$$

## Depends on

- [The slit-strip extremal potential and zero law](strip-potential-and-zero-law.md) for the site count $N$
- [Complex hyperbolic tangent](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-hyperbolic-tangent.md) and [complex hyperbolic cosine](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-hyperbolic-cosine.md)
- [Schwartz functions](../../../Analysis/distributions/tempered-distributions/definitions-and-examples/schwartz-space.md)
- [Planar radial Fourier transform in the shifted-dimension variable](radial-j0-transform.md)
- [An integrable function](../../../MeasureTheory/integration/bochner-integration-and-integrability/bochner-integrability/an-integrable-function.md)

## Proof depends on

- [Detuned strip sites and locally uniform paired hyperbolic product](detuned-strip-sites-and-locally-uniform-paired-hyperbolic-product.md)
- [Cauchy's estimate for derivatives](../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/cauchy-estimate-for-derivatives.md)
- [Taylor series of a holomorphic function on an open disc](../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/taylor-series-on-open-disc.md)
- [Nonnegative polar integration on the complex plane](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/integration-in-planar-polar-coordinates/nonnegative-polar-integration-on-the-complex-plane.md) and [change of variables on the line](../../../Analysis/real-functions/integration/change-of-variables-on-an-interval.md)
- [Fourier transform on the Schwartz space](../../../Analysis/harmonic-analysis/fourier-transform/fourier-transform-clm.md)
- [Fourier inversion formula](../../../Analysis/harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)

## Sources

The decay estimate, Schwartz regularity and Fourier identities are derived here.

- ATLAS, *The slit-strip extremal potential and zero law*, for the site count only (not read; unverified).
