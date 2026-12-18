# Radon representation with a unit vector density

Let $n,m\ge1$. Suppose $L:C_c(\mathbb R^n;\mathbb R^m)\to\mathbb R$ is real linear and bounded in the supremum norm on tests supported in each fixed compact set. Then there is a positive Radon measure $\mu$ on $\mathbb R^n$ and a $\mu$-measurable function $\sigma:\mathbb R^n\to\mathbb R^m$ such that

$$
 |\sigma(x)|=1\quad\text{for }\mu\text{-almost every }x,\qquad
 L(g)=\int_{\mathbb R^n}g(x)\cdot\sigma(x)\,d\mu(x)
 \quad\text{for every }g\in C_c(\mathbb R^n;\mathbb R^m).
$$

The pairing is the ordinary Euclidean dot product. The measure constructed from the open-set unit tests may be taken for $\mu$; the conclusion does not require finite total mass.

## Depends on

- [Variation measure from unit tests on open sets](variation-from-unit-tests-on-open-sets.md): the variation measure of the functional.
- [Compact-by-compact bounds on vector tests](compact-by-compact-bounds-on-vector-tests.md)
- [Regular measure](../radon-measures/regular.md)
- [Almost everywhere](../../measures-and-countable-additivity/measures/ae.md)
- [Measurable function](../../../measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Bochner integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Additive envelope of weighted vector tests](additive-envelope-of-weighted-vector-tests.md): for a unit coordinate vector $e$, the scalar functional $h\mapsto L(he)$ is dominated by $\int |h|\,d\mu$.
- [Smooth compactly supported functions are dense in $L^p$](../../../lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): compactly supported continuous scalar tests are dense in $L^1(\mu)$, so the coordinate functionals extend there.
- [The dual of $L^1$ is $L^\infty$ for a σ-finite measure](../../../lp-spaces/duality-of-lp-spaces/dual-of-l1/l1-dual-sigma-finite.md): the coordinate extensions have essentially bounded densities since a Euclidean Radon measure is sigma-finite. The finite collection of coordinate densities gives the vector pairing.
- [Variation measure from unit tests on open sets](variation-from-unit-tests-on-open-sets.md): on each open set of finite mass, the supremum over supported unit tests identifies that mass with the integral of the length of the density.

## Expansion

Attach the approximation by unit-bounded continuous vector tests on finite-mass open sets used to obtain the almost-everywhere normalization in Kinnunen, Theorem 5.6, step (8).

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§5.2, Theorem 5.6, (5.7), p. 124](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=127), [proof steps (7–8), pp. 128–129](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=131), and [§5.1, Theorem 5.2, p. 115](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=118) (scalar duality used on each coordinate).
