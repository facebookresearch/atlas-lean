# Weighted rectangle for the completed zeta function

Let $k:\mathbb R\to\mathbb C$ be twice continuously differentiable with compact support. Use the [test transform](weil-test-transform.md) $h_k(z)=\int_{\mathbb R}k(u)e^{izu}\,du$ and $H_k(s)=h_k((s-1/2)/i)$. Write $Z(s)$ for the meromorphic continuation of $\pi^{-s/2}\Gamma(s/2)\zeta(s)$, with $\Gamma$ the Euler gamma function. Take $\rho$ over the distinct zeros of the Riemann zeta function $\zeta$ with $0<\operatorname{Re}\rho<1$, including both signs of the ordinate. Write $m_\rho$ for the order of vanishing at $\rho$.

For real $1<c\le 3/2$ and $R\ge7$, let $D$ be the rectangle $1-c\le\operatorname{Re}s\le c$, $|\operatorname{Im}s|\le R$. Assume $Z$ is nonzero on both horizontal edges. The set of strip zeros with $|\operatorname{Im}\rho|<R$ is finite, and with the boundary oriented counterclockwise,

$$\frac{1}{2\pi i}\oint_{\partial D}H_k(s)\frac{Z'(s)}{Z(s)}\,ds
=\sum_{|\operatorname{Im}\rho|<R}m_\rho H_k(\rho)-H_k(0)-H_k(1).$$

## Depends on

- [Test transform for the zeta explicit formula](weil-test-transform.md)
- [The open critical strip](open-critical-strip.md)
- [Count with multiplicity](count-with-multiplicity.md)

## Proof depends on

- [Entireness of the Fourier–Laplace transform for compact support](../../../../../Analysis/harmonic-analysis/fourier-transform/fourier-laplace-transform/differentiable-fourier-laplace.md)
- [Argument principle with a holomorphic weight](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/argument-principle/weights-and-signed-winding/argument-principle-with-weight.md)
- [Argument principle on a piecewise-smooth Jordan contour](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/argument-principle/argument-principle-on-a-piecewise-smooth-jordan-contour.md)
- [Zeros in a window](window-zeros.md)
- [Basic properties of the Riemann xi function](../../riemann-xi-function/riemann-xi-entire-functional-equation-an.md)
- [The xi function in terms of the completed zeta function](../../riemann-xi-function/riemann-xi-eq-mul-completed-riemann-zeta.md)
- [The complex gamma function has no zeros away from its poles](../../../../../Analysis/special-functions/gamma-function/gamma-function-no-zeros.md), for the zero multiplicities.

## Sources

- Anthropic, *Zeta23*, revision `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`: [`IsNontrivialZero, zeroMult`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/Statement.lean#L38-L46), [`rectangle_identity`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/WeilEF/Contour.lean#L27-L39).
- [Library build and axiom audit](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/AUDIT.md#L204-L221), carried over by the [comment revision note](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/AUDIT.md#L236-L247) and the [layout revision note](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/AUDIT.md#L251-L277).
