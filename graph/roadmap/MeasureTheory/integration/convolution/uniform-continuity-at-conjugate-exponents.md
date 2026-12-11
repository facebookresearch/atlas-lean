# Uniform continuity of convolution at conjugate exponents

Let $n\ge1$. For $1\le p\le\infty$, let $p'$ satisfy $1/p+1/p'=1$, with $1/\infty=0$. Take real Lebesgue-measurable representatives $f\in L^p(\mathbb R^n)$ and $g\in L^{p'}(\mathbb R^n)$. At every $x\in\mathbb R^n$ the integral

$$
 F(x)=\int_{\mathbb R^n}f(x-y)g(y)\,dy
$$

converges absolutely. The resulting function is uniformly continuous on $\mathbb R^n$ and satisfies $\sup_x|F(x)|\le\|f\|_p\|g\|_{p'}$.

More precisely, if $p<\infty$ and $(\tau_h f)(y)=f(y+h)$, then for all $x,h\in\mathbb R^n$,

$$
 |F(x+h)-F(x)|\le \|\tau_h f-f\|_p\,\|g\|_{p'}.
$$

At $p=\infty$ the finite-exponent factor is $g\in L^1$; it is this factor that can be translated in the estimate proving uniform continuity.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [The space $L^p$ of a measure](../../lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Uniform continuity of a function on a subset](../../../Topology/uniform-spaces/uniform-continuity-real.md)

## Proof depends on

- [Hölder's inequality for functions with values in $[0, \infty]$](../../lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): for finite conjugate exponents, apply Hölder first to the product and then to the difference of translates. At either endpoint use the essential bound of the $L^\infty$ factor instead.
- [Change of variables on an injective differentiable image](../../../Analysis/real-functions/multivariable-calculus/change-of-variables-on-an-injective-differentiable-image.md): reflection and translation preserve Lebesgue measure, so the norm of a translated difference depends on the displacement, not on the observation point.

## Expansion

Attach continuity of translations in the finite-exponent norm from Kinnunen, Theorem 1.61, used to make the increment estimate uniform in the observation point.

## Related topics

- [Convolution of an integrable and a bounded function is uniformly continuous](uniform-continuity-of-convolutions/uniform-continuous-convolution-integrabl.md): the integrable and bounded endpoint.
- [Convolution of two square-integrable functions is continuous and vanishes at infinity](../../../Analysis/harmonic-analysis/fourier-transform/continuous-and-tendsto-cocompact-convolu.md): for two square-integrable factors, the convolution also tends to zero at infinity.

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§3.1, Theorem 3.7, p. 61](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=64) and [its translation estimate and proof, p. 62](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=65); [§1.7, Theorem 1.61, pp. 30–31](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=33).
