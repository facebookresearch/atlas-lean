# Complex transform of the correlation test

Let $f,g:\mathbb R\to\mathbb C$ be continuous and compactly supported. Write $\widetilde g(u)=\overline{g(-u)}$ and let $k=f*\widetilde g$, so that $k(x)=\int_{\mathbb R}f(t)\overline{g(t-x)}\,dt$. Use the [test transform](weil-test-transform.md) $h_v(z)=\int_{\mathbb R}v(u)e^{izu}\,du$. For every $z\in\mathbb C$,

$$h_k(z)=h_f(z)\overline{h_g(\overline z)}.$$

## Depends on

- [Test transform for the zeta explicit formula](weil-test-transform.md)

## Sources

- Anthropic, *Zeta23*, revision `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`: [`tilde, weilTest`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/ExplicitFormula.lean#L47-L52), [`paperFT_weilTest`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/ExplicitFormula.lean#L189-L191).
- [Library build and axiom audit](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/AUDIT.md#L204-L221), carried over by the [comment revision note](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/AUDIT.md#L236-L247) and the [layout revision note](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/AUDIT.md#L251-L277).
