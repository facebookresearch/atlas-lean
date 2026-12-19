# Coordinate densities for a functional on vector tests

Let $n,m\ge 1$ be integers. Let $L:C_c(\mathbb R^n;\mathbb R^m)\to\mathbb R$ be a locally bounded real linear functional, and let $\mu$ be its variation measure from unit tests on open sets. Write $e_1,\ldots,e_m$ for the standard basis of $\mathbb R^m$.

There are $\mu$-measurable real functions $\sigma_1,\ldots,\sigma_m$ in $L^\infty(\mu)$ such that, for $1\le j\le m$ and every real $h\in C_c(\mathbb R^n)$,

$$
L(h e_j)=\int_{\mathbb R^n}h\sigma_j\,d\mu.
$$

With $\sigma=(\sigma_1,\ldots,\sigma_m)$, the representation on vector tests is

$$
L(g)=\int_{\mathbb R^n}g\cdot\sigma\,d\mu\qquad(g\in C_c(\mathbb R^n;\mathbb R^m)),
$$

where the dot denotes the Euclidean inner product. No normalization of $\sigma$ is assumed.

## Depends on

- [Compact-by-compact bounds on vector tests](compact-by-compact-bounds-on-vector-tests.md)
- [Variation measure from unit tests on open sets](variation-from-unit-tests-on-open-sets.md)
- [Regular measure](../radon-measures/regular.md)
- [Measurable function](../../../measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Completion of a measure](../../completion-of-measures-and-null-measurable-sets/completed-measure.md)
- [Almost everywhere](../../measures-and-countable-additivity/measures/ae.md)
- [Bochner integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [The space $L^p$ of a measure](../../../lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Additive envelope of weighted vector tests](additive-envelope-of-weighted-vector-tests.md)
- [Smooth compactly supported functions are dense in $L^p$](../../../lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md)
- [Unique bounded extension of a bounded linear map from a dense subspace](../../../../Analysis/operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-extension-and-operator-convergence/bounded-extension-from-a-dense-subspace.md)
- [The dual of $L^1$ is $L^\infty$ for a σ-finite measure](../../../lp-spaces/duality-of-lp-spaces/dual-of-l1/l1-dual-sigma-finite.md)

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026 (PDF of 2 April 2026), [§5.2, Theorem 5.6, proof step (7), pp. 128–129](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=131) (coordinate functionals and pairing), and [§5.1, Theorem 5.2, p. 115](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=118) (scalar duality at $p=1$).
