# Vague convergence on compactly supported tests

Let $\mu_1,\mu_2,\ldots$ and $\mu$ be positive Radon measures on $\mathbb R^n$. Integrate with respect to the Borel measures they induce. The sequence converges *vaguely* to $\mu$ if

$$
\lim_{j\to\infty}\int_{\mathbb R^n} f\,d\mu_j=\int_{\mathbb R^n} f\,d\mu
\qquad\text{for every } f\in C_c(\mathbb R^n).
$$

Here $C_c(\mathbb R^n)$ consists of real continuous functions for which the closure of $\{x:f(x)\ne0\}$ is compact. This is the test class in Kinnunen’s definition of weak convergence of Radon measures.

## Depends on

- [Regular measure](../radon-measures/regular.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Bochner integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Borel σ-algebra](../../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§5.3, Definition 5.12, p. 131](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=134); [§1.6, Definition 1.54, p. 26](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=29) for compact support, and [§4.1, Definition 4.1(3), p. 86](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=89) for the Radon outer-measure convention.
