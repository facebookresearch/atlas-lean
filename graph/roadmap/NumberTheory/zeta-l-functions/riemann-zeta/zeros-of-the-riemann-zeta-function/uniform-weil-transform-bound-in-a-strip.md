# Uniform bound for the Weil transform in a strip

A quadratic majorant in the real part controls the whole closed strip, including the origin.

Let $k:\mathbb R\to\mathbb C$ be twice continuously differentiable and Lebesgue integrable. Suppose $B\ge0$ and $k(u)=0$ for $|u|>B$. Write $h_k(z)=\int_{\mathbb R}k(u)e^{izu}\,du$ with $i^2=-1$, and $\|g\|_1=\int_{\mathbb R}|g(u)|\,du$. For $z\in\mathbb C$ with $|\operatorname{Im}z|\le1$,

$$
|h_k(z)|\le\frac{2e^B(\|k\|_1+\|k''\|_1)}{1+(\operatorname{Re}z)^2}.
$$

## Depends on

- [Test transform for the zeta explicit formula](weil-test-transform.md)

## Proof depends on

- [Quadratic decay of the Weil transform away from zero](quadratic-decay-of-the-weil-transform.md)

## Sources

- Anthropic, *Zeta23*, revision `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`: [`Zeta23.WeilEF.norm_paperFT_le_uniform`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/WeilEF/VerticalLine.lean#L577-L608), using [the absolute integral bound](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/Poisson/PaperFT.lean#L80-L90); [use in the gamma integral](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/WeilEF/VerticalLine.lean#L694-L705).
- [Library build and axiom audit](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/AUDIT.md#L204-L221), carried over by the [comment revision note](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/AUDIT.md#L236-L247) and the [layout revision note](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/AUDIT.md#L251-L277).
