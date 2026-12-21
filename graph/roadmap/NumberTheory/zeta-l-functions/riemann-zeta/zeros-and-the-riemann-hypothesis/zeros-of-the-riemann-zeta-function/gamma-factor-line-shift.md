# Shift to the critical line for the real gamma factor

Let $k:\mathbb R\to\mathbb C$ be twice continuously differentiable with compact support. Use the [test transform](weil-test-transform.md) $h_k(z)=\int_{\mathbb R}k(u)e^{izu}\,du$ and $H_k(s)=h_k((s-1/2)/i)$. Put $\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)$, where $\Gamma$ is the Euler gamma function, and write $D(s)=\Gamma_{\mathbb R}'(s)/\Gamma_{\mathbb R}(s)$.

For real $1<c\le3/2$ and $s_t=c+it$ with $t\in\mathbb R$,

$$\int_{\mathbb R}\bigl(H_k(s_t)+H_k(1-s_t)\bigr)D(s_t)\,dt
=\int_{\mathbb R}h_k(t)\bigl(D(1/2+it)+D(1/2-it)\bigr)\,dt.$$

## Depends on

- [Test transform for the zeta explicit formula](weil-test-transform.md)

## Proof depends on

- [Cauchy–Goursat theorem for rectangles](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-over-rectangles/boundary-integral-eq-zero.md)
- [Entireness of the Fourier–Laplace transform for compact support](../../../../../Analysis/harmonic-analysis/fourier-transform/fourier-laplace-transform/differentiable-fourier-laplace.md)
- [Uniform bound for the Weil transform in a strip](uniform-weil-transform-bound-in-a-strip.md)
- [The complex gamma function has no zeros away from its poles](../../../../../Analysis/special-functions/gamma-function/gamma-function-no-zeros.md)

## Expansion

The uniform digamma bound $|\psi(s)|\le C\log(2+|\operatorname{Im}s|)$ for $1/4\le\operatorname{Re}s\le 1$, where $\psi=\Gamma'/\Gamma$.

## Sources

- Anthropic, *Zeta23*, revision `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`: [`gamma_line_shift`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/WeilEF/VerticalLine.lean#L643-L647).
- [Library build and axiom audit](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/AUDIT.md#L204-L221), carried over by the [comment revision note](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/AUDIT.md#L236-L247) and the [layout revision note](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/AUDIT.md#L251-L277).
