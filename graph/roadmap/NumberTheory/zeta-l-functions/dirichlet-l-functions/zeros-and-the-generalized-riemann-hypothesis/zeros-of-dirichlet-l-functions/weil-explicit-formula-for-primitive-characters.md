# Weil explicit formula for a primitive Dirichlet character

Let $k:\mathbb R\to\mathbb C$ be twice continuously differentiable with compact support and $h(z)=\int_{\mathbb R} k(u)e^{izu}\,du$. For a strip zero $\rho$, set $\gamma_\rho=(\rho-1/2)/i$ and let $m_\rho$ be its order of vanishing. The zero series below is absolutely convergent and includes both signs of the ordinate.
Fix a primitive complex character $\chi$ of modulus $q>1$, of parity $\kappa\in\{0,1\}$ with $\chi(-1)=(-1)^\kappa$. For the zeros of $L(s,\chi)$ the formula is

$$
\sum_\rho m_\rho h(\gamma_\rho)=-\sum_{n\ge1}\frac{\Lambda(n)}{\sqrt n}\bigl(\chi(n)k(\log n)+\overline{\chi(n)}k(-\log n)\bigr)+\frac{1}{2\pi}\int_{\mathbb R}h(r)\bigl(\operatorname{Re}\psi(1/4+\kappa/2+ir/2)+\log(q/\pi)\bigr)\,dr,
$$

where $\Lambda$ is the von Mangoldt function and $\psi=\Gamma'/\Gamma$. In particular the negative-frequency prime term uses the conjugate coefficient, and no zeta pole term occurs.

## Depends on

- [Dirichlet character of a given modulus](../../conductors-and-primitive-dirichlet-characters/is-dirichlet-character-modulus.md)
- [Fourier–Laplace transform](../../../../../Analysis/harmonic-analysis/fourier-transform/fourier-laplace-transform/fourier-laplace.md) at $-z/(2\pi)$
- [Von Mangoldt function](../../../../arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/the-von-mangoldt-function/von-mangoldt-function.md)
- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Complex logarithmic derivative](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/argument-principle/complex-logarithmic-derivative.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Zeros in a window](../../../riemann-zeta/zeros-and-the-riemann-hypothesis/zeros-of-the-riemann-zeta-function/window-zeros.md)
- [The open critical strip](../../../riemann-zeta/zeros-and-the-riemann-hypothesis/zeros-of-the-riemann-zeta-function/open-critical-strip.md)
- [Multiplicity of a zero of an analytic germ](../../../../../Analysis/calculus-in-normed-spaces/analytic-maps/analytic-order-of-vanishing/the-multiplicity-of-a-zero-of-an-analytic-germ.md)
- [Count with multiplicity](../../../riemann-zeta/zeros-and-the-riemann-hypothesis/zeros-of-the-riemann-zeta-function/count-with-multiplicity.md)

## Proof depends on

- [Argument principle for a piecewise smooth Jordan contour](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/argument-principle/argument-principle-on-a-piecewise-smooth-jordan-contour.md)
- [Argument principle with a holomorphic weight](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/argument-principle/weights-and-signed-winding/argument-principle-with-weight.md)
- [Entire Fourier–Laplace transform of a compactly supported integrable function](../../../../../Analysis/harmonic-analysis/fourier-transform/fourier-laplace-transform/differentiable-fourier-laplace.md)
- [Functional equation of a primitive Dirichlet L-function](../primitive-weil-formula/primitive-functional-equation.md)
- [Nonvanishing of a primitive Dirichlet L-function for $\operatorname{Re}s\ge1$](re-lt-one-of-lfunction-eq-zero.md)
- [Local primitive L-function zero count](primitive-dirichlet-dyadic-zero-count.md)
- [Cauchy–Goursat theorem for rectangles](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-over-rectangles/boundary-integral-eq-zero.md)
- [Gamma factor at a real place](../../../../../Analysis/special-functions/gamma-function/the-real-archimedean-gamma-factor/deligne-s-gamma-factor-at-a-real-place.md)
- [Nonvanishing of the gamma function away from its poles](../../../../../Analysis/special-functions/gamma-function/gamma-function-no-zeros.md)
- [Analyticity of the digamma function](../../../../../Analysis/special-functions/gamma-function/digamma-and-trigamma-functions/analytic-at-digamma.md)
- [Conjugation of the complex gamma function](../../../../../Analysis/special-functions/gamma-function/euler-gamma-function/conjugation-of-the-complex-gamma-function.md)

## Expansion

The remaining contour estimates concern the logarithmic derivative of the completed L-function on
$1-c\le\operatorname{Re}s\le c$ at heights $\pm T_j$ avoiding zeros, for fixed $c>1$ and $T_j\to\infty$.
Also needed are the identification of the completed zeros with the strip zeros, including orders,
and the absolutely convergent archimedean integral with the stated parity and conductor terms.
Two further prerequisites are a bound for the absolute tail of the zero sum over
$|\operatorname{Im}\rho|>T$ for $T\ge2$ and the identities expressing the two smoothed twisted
von Mangoldt sums as absolutely convergent vertical integrals on $\operatorname{Re}s=c$.

Establish the full-line formula by moving the contour and applying the primitive functional equation, with the exact parity and conductor shifts. Specialize to correlation test functions to identify the zero-side and twisted prime-side Gram entries. A truncated Perron formula does not provide this bilinear equality.

## Related topics

- [Weil explicit formula for the zeta zero configuration](../../../riemann-zeta/zeros-and-the-riemann-hypothesis/zeros-of-the-riemann-zeta-function/weil-explicit-formula-for-zeta.md)

## Sources

- Anthropic, [formalized argument](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/ThmE/EFLitChi.lean#L30-L49).
- Anthropic, [formalized argument](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/ThmE/MainChi.lean#L25-L47).
