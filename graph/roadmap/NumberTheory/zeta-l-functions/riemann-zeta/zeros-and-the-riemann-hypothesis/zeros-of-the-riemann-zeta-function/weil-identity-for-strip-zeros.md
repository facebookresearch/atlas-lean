# Weil identity for the strip zeros of zeta

Let $k:\mathbb R\to\mathbb C$ be twice continuously differentiable with compact support. Use the [test transform](weil-test-transform.md) $h_k(z)=\int_{\mathbb R}k(u)e^{izu}\,du$. Take $\rho$ over the distinct zeros of the Riemann zeta function $\zeta$ with $0<\operatorname{Re}\rho<1$, including both signs of the ordinate. Write $m_\rho$ for the order of vanishing at $\rho$ and $\gamma_\rho=(\rho-1/2)/i$.

Let $\Lambda$ be the von Mangoldt function and $\psi=\Gamma'/\Gamma$ the digamma function. With an absolutely convergent series on the left,

$$\begin{aligned}
\sum_\rho m_\rho h_k(\gamma_\rho)
&=h_k(i/2)+h_k(-i/2)\\
&\quad-\sum_{n\ge1}\frac{\Lambda(n)}{\sqrt n}\bigl(k(\log n)+k(-\log n)\bigr)\\
&\quad+\frac{1}{2\pi}\int_{\mathbb R} h_k(t)\bigl(\operatorname{Re}\psi(1/4+it/2)-\log\pi\bigr)\,dt.
\end{aligned}$$

## Depends on

- [Test transform for the zeta explicit formula](weil-test-transform.md)
- [The open critical strip](open-critical-strip.md)
- [Count with multiplicity](count-with-multiplicity.md)
- [Von Mangoldt function](../../../../arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/the-von-mangoldt-function/von-mangoldt-function.md)

## Proof depends on

- [Absolute convergence of the Weil zero sum](absolute-convergence-of-the-weil-zero-sum.md)
- [Vertical-line identity for the completed zeta function](folded-vertical-line-for-zeta.md)
- [Prime sum from the logarithmic derivative of zeta](prime-side-of-the-weil-transform.md)
- [Shift to the critical line for the real gamma factor](gamma-factor-line-shift.md)
- [Paired logarithmic derivatives of the real gamma factor](paired-gamma-logarithmic-derivatives.md)
- [Logarithmic derivative of a product](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/argument-principle/logarithmic-derivative-of-a-product.md)

## Sources

- Anthropic, *Zeta23*, revision `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`: [`literatureRHS, EF_lit`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/ExplicitFormula.lean#L61-L84), [`Hfn_mirror`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/WeilEF/Main.lean#L23-L26), [`EF_lit_zeta`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/WeilEF/Main.lean#L51-L266), [`EF_lit_zetaZeroConfig`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/WeilEF/Main.lean#L268-L270), [`zetaSeam, zetaZeroConfig`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/Statement/SeamClosed.lean#L22-L29).
- [Library build and axiom audit](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/AUDIT.md#L204-L221), carried over by the [comment revision note](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/AUDIT.md#L236-L247) and the [layout revision note](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/AUDIT.md#L251-L277).
