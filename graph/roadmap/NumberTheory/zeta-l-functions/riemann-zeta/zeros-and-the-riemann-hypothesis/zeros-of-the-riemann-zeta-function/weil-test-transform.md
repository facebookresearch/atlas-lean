# Test transform for the zeta explicit formula

For a function $k:\mathbb R\to\mathbb C$, use the positive sign in the exponential and no scale factor in the frequency. The transform at $z\in\mathbb C$ and its version in the zeta variable $s\in\mathbb C$ are

$$h_k(z)=\int_{\mathbb R} k(u)\exp(izu)\,du,\qquad H_k(s)=h_k\left(\frac{s-1/2}{i}\right).$$

Here $i^2=-1$. The integral is with respect to Lebesgue measure, with value zero by convention if the integrand is not integrable.

## Sources

- Anthropic, *Zeta23*, revision `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`: [`paperFT`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/Defs.lean#L44), [`Hfn`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/WeilEF/VerticalLine.lean#L38).
- [Library build and axiom audit](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/AUDIT.md#L204-L221), carried over by the [comment revision note](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/AUDIT.md#L236-L247) and the [layout revision note](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/AUDIT.md#L251-L277).
