# Vertical-line identity for the completed zeta function

Let $k:\mathbb R\to\mathbb C$ be twice continuously differentiable with compact support. Use the [test transform](weil-test-transform.md) $h_k(z)=\int_{\mathbb R}k(u)e^{izu}\,du$ and $H_k(s)=h_k((s-1/2)/i)$. Write $Z(s)$ for the meromorphic continuation of $\pi^{-s/2}\Gamma(s/2)\zeta(s)$, with $\Gamma$ the Euler gamma function. Take $\rho$ over the distinct zeros of the Riemann zeta function $\zeta$ with $0<\operatorname{Re}\rho<1$, including both signs of the ordinate. Write $m_\rho$ for the order of vanishing at $\rho$.

For each real $1<c\le3/2$, put $s_t=c+it$ for $t\in\mathbb R$. Then

$$\frac{1}{2\pi}\int_{\mathbb R}\bigl(H_k(s_t)+H_k(1-s_t)\bigr)\frac{Z'(s_t)}{Z(s_t)}\,dt
=\sum_\rho m_\rho H_k(\rho)-H_k(0)-H_k(1).$$

## Depends on

- [Test transform for the zeta explicit formula](weil-test-transform.md)
- [The open critical strip](open-critical-strip.md)
- [Count with multiplicity](count-with-multiplicity.md)

## Proof depends on

- [Uniform bound for the Weil transform in a strip](uniform-weil-transform-bound-in-a-strip.md)
- [Weighted rectangle for the completed zeta function](weighted-zeta-rectangle.md)
- [Absolute convergence of the Weil zero sum](absolute-convergence-of-the-weil-zero-sum.md)

## Expansion

Separate the choice of heights avoiding zeros, decay of the two horizontal integrals, reflection of the left vertical side, and the limits of the truncated integral and zero sum.

## Sources

- Anthropic, *Zeta23*, revision `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`: [`IsNontrivialZero, zeroMult`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/Statement.lean#L38-L46), [`zetaSeam, zetaZeroConfig`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/Statement/SeamClosed.lean#L22-L29), [`full_line_identity`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/WeilEF/FullLineAssembly.lean#L39-L88), [`good_heights`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/WeilEF/GoodHeights.lean#L330-L334), [`horizontal_vanish`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/WeilEF/Horizontal.lean#L27-L36), [`verticals_eq`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/WeilEF/FullLine.lean#L369-L373), [`tendsto_interval_Fline`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/WeilEF/FullLine.lean#L415-L417), [`zero_sum_limit`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/WeilEF/ZeroSumLimit.lean#L26-L32).
- [Library build and axiom audit](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/AUDIT.md#L204-L221), carried over by the [comment revision note](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/AUDIT.md#L236-L247) and the [layout revision note](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/AUDIT.md#L251-L277).
