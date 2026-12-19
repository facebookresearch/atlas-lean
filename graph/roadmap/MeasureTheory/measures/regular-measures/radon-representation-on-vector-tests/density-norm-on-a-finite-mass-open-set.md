# Integral of the density norm on a finite-mass open set

Let $n,m\ge 1$ be integers. Let $L:C_c(\mathbb R^n;\mathbb R^m)\to\mathbb R$ be a locally bounded real linear functional, and let $\mu$ be its variation measure from unit tests on open sets. Let $\sigma:\mathbb R^n\to\mathbb R^m$ be a $\mu$-measurable field with coordinates in $L^\infty(\mu)$ representing $L$, that is,

$$
L(g)=\int_{\mathbb R^n}g\cdot\sigma\,d\mu\qquad(g\in C_c(\mathbb R^n;\mathbb R^m)).
$$

For every open $U\subseteq\mathbb R^n$ of finite $\mu$-measure, including $\mu(U)=0$, there are tests $g_k\in C_c(\mathbb R^n;\mathbb R^m)$ with

$$
\|g_k\|_\infty\le1,\qquad \operatorname{supp}g_k\subseteq U,\qquad
g_k(x)\cdot\sigma(x)\longrightarrow |\sigma(x)|
\quad\text{for }\mu\text{-almost every }x\in U.
$$

On $U$ the function $|\sigma|$ is integrable, $|g_k\cdot\sigma|\le |\sigma|$ and

$$
\int_U |\sigma(x)|\,d\mu(x)=\mu(U).
$$

The norm and dot product are Euclidean.

## Depends on

- [Compact-by-compact bounds on vector tests](compact-by-compact-bounds-on-vector-tests.md)
- [Variation measure from unit tests on open sets](variation-from-unit-tests-on-open-sets.md)
- [Regular measure](../radon-measures/regular.md)
- [Measurable function](../../../measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Completion of a measure](../../completion-of-measures-and-null-measurable-sets/completed-measure.md)
- [Almost everywhere](../../measures-and-countable-additivity/measures/ae.md)
- [Bochner integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [The space $L^p$ of a measure](../../../lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Coordinate densities for a functional on vector tests](coordinate-densities-for-a-functional-on-vector-tests.md)

## Proof depends on

- [Variation measure from unit tests on open sets](variation-from-unit-tests-on-open-sets.md)
- [Continuous approximation of a measurable vector field on a set of finite measure](unit-tests-approaching-the-density-pairing.md)
- [Urysohn's lemma](../../../../Topology/general-topology/urysohn-lemma.md)
- [First Borel–Cantelli lemma for outer measures](../../../../Probability/foundations/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Monotonicity of the integral of integrable functions](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)
- [Dominated convergence theorem along a countably generated filter](../../../integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026 (PDF of 2 April 2026), [§5.2, Theorem 5.6, proof step (8), p. 129](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=132) (the supported unit tests, dominated limit and two inequalities for the representing field on an open set of finite measure).
