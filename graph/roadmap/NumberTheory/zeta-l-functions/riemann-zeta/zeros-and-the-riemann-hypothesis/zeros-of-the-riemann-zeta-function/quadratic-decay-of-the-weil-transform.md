# Quadratic decay of the Weil transform away from zero

The second derivative controls the test transform at nonzero complex frequencies, with an exponential factor for the imaginary part.

Let $k:\mathbb R\to\mathbb C$ be twice continuously differentiable and let $B\in\mathbb R$ satisfy $|u|\le B$ whenever $k(u)\ne0$. Write $h_k(z)=\int_{\mathbb R} k(u)e^{izu}\,du$ with $i^2=-1$. For every $z\in\mathbb C\setminus\{0\}$,

$$
|h_k(z)|\le \frac{e^{B|\operatorname{Im}z|}}{|z|^2}\int_{\mathbb R}|k''(u)|\,du.
$$

## Depends on

- [Test transform for the zeta explicit formula](weil-test-transform.md)

## Proof depends on

- [Whole-line integration by parts for integrable products](../../../../../Analysis/real-functions/integration/evaluations-of-definite-and-improper-integrals/improper-integrals/whole-line-integration-by-parts-for-integrable-products.md)

## Sources

- Anthropic, *Zeta23*, revision `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`: [`Zeta23.norm_paperFT_le_div`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/Poisson/PaperFT.lean#L139-L160), with [the derivative identities](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/Poisson/PaperFT.lean#L93-L123); [use in the zero sum](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/WeilEF/ZeroSummability.lean#L189-L202).
- [Library build and axiom audit](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/AUDIT.md#L204-L221), carried over by the [comment revision note](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/AUDIT.md#L236-L247) and the [layout revision note](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/AUDIT.md#L251-L277).
