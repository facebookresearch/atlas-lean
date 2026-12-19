# Absolute convergence of the Weil zero sum

Let $k:\mathbb R\to\mathbb C$ be twice continuously differentiable with compact support. Use the [test transform](weil-test-transform.md) $h_k(z)=\int_{\mathbb R}k(u)e^{izu}\,du$. Take $\rho$ over the distinct zeros of the Riemann zeta function $\zeta$ with $0<\operatorname{Re}\rho<1$, including both signs of the ordinate. Write $m_\rho$ for the order of vanishing at $\rho$ and $\gamma_\rho=(\rho-1/2)/i$.

The zero sum with these multiplicities converges absolutely:

$$\sum_\rho m_\rho\,|h_k(\gamma_\rho)|<\infty.$$

## Depends on

- [Test transform for the zeta explicit formula](weil-test-transform.md)
- [The open critical strip](open-critical-strip.md)
- [Count with multiplicity](count-with-multiplicity.md)

## Proof depends on

- [Quadratic decay of the Weil transform away from zero](quadratic-decay-of-the-weil-transform.md)
- [Zeros in a window](window-zeros.md)
- [Local zeta zero count](dyadic-riemann-von-mangoldt-and-local-count.md)

## Sources

- Anthropic, *Zeta23*, revision `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`: [`IsNontrivialZero, zeroMult`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/Statement.lean#L38-L46), [`zetaSeam, zetaZeroConfig`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/Statement/SeamClosed.lean#L22-L29), [`EF_zero_sum_summable_gen`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/WeilEF/ZeroSummability.lean#L163-L167), [`EF_zero_sum_summable`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/WeilEF/ZeroSummability.lean#L241-L246).
- [Library build and axiom audit](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/AUDIT.md#L204-L221), carried over by the [comment revision note](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/AUDIT.md#L236-L247) and the [layout revision note](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/AUDIT.md#L251-L277).
