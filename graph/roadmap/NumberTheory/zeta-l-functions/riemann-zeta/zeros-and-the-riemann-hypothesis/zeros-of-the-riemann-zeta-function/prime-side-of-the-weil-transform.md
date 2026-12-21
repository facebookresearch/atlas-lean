# Prime sum from the logarithmic derivative of zeta

Let $k:\mathbb R\to\mathbb C$ be twice continuously differentiable with compact support. Use the [test transform](weil-test-transform.md) $h_k(z)=\int_{\mathbb R}k(u)e^{izu}\,du$ and $H_k(s)=h_k((s-1/2)/i)$. Let $\zeta$ be the Riemann zeta function and $\Lambda$ the von Mangoldt function. For every real $c>1$,

$$\frac{1}{2\pi}\int_{\mathbb R}H_k(c+it)\left(-\frac{\zeta'(c+it)}{\zeta(c+it)}\right)dt
=\sum_{n\ge1}\frac{\Lambda(n)}{\sqrt n}k(\log n).$$

## Depends on

- [Test transform for the zeta explicit formula](weil-test-transform.md)
- [Von Mangoldt function](../../../../arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/the-von-mangoldt-function/von-mangoldt-function.md)

## Proof depends on

- [Fourier inversion formula](../../../../../Analysis/harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)
- [Quadratic decay of the Weil transform away from zero](quadratic-decay-of-the-weil-transform.md)
- [Dirichlet series of the twisted von Mangoldt function as a logarithmic derivative](../../../dirichlet-l-functions/dirichlet-series-of-arithmetic-functions/l-series-twist-von-mangoldt.md), for $N=1$.

## Sources

- Anthropic, *Zeta23*, revision `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`: [`prime_side_line`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/WeilEF/VerticalLine.lean#L220-L225).
- [Library build and axiom audit](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/AUDIT.md#L204-L221), carried over by the [comment revision note](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/AUDIT.md#L236-L247) and the [layout revision note](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/AUDIT.md#L251-L277).
