# Radon representation by a unit vector field

Let $n,m\ge1$. Suppose $L:C_c(\mathbb R^n;\mathbb R^m)\to\mathbb R$ is real linear and bounded in the supremum norm on tests supported in each fixed compact set. Then there is a positive Radon measure $\mu$ on $\mathbb R^n$ and a $\mu$-measurable function $\sigma:\mathbb R^n\to\mathbb R^m$ such that

$$
 |\sigma(x)|=1\quad\text{for }\mu\text{-almost every }x,\qquad
 L(g)=\int_{\mathbb R^n}g(x)\cdot\sigma(x)\,d\mu(x)
 \quad\text{for every }g\in C_c(\mathbb R^n;\mathbb R^m).
$$

The pairing is the ordinary Euclidean dot product. The measure constructed from the open-set unit tests may be taken for $\mu$; the conclusion does not require finite total mass.

## Depends on

- [Compact-by-compact bounds on vector tests](compact-by-compact-bounds-on-vector-tests.md)
- [Variation measure from unit tests on open sets](variation-from-unit-tests-on-open-sets.md)
- [Regular measure](../radon-measures/regular.md)
- [Measurable function](../../../measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Completion of a measure](../../completion-of-measures-and-null-measurable-sets/completed-measure.md)
- [Almost everywhere](../../measures-and-countable-additivity/measures/ae.md)
- [Bochner integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Coordinate densities for a functional on vector tests](coordinate-densities-for-a-functional-on-vector-tests.md)
- [Integral of the density norm on a finite-mass open set](density-norm-on-a-finite-mass-open-set.md)
- [Regular measure](../radon-measures/regular.md)

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026 (PDF of 2 April 2026), [§5.2, Theorem 5.6, (5.7) and proof step (1), pp. 124–125](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=127) (local bound, representation and choice of measure), and [steps (7–8), pp. 128–129](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=131) (coordinate densities and almost-everywhere normalization).
