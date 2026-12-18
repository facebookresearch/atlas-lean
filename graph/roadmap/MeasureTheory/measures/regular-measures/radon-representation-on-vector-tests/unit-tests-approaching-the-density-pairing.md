# Unit tests approaching the density pairing on an open set

Let $n,m\ge 1$ be integers. Let $L:C_c(\mathbb R^n;\mathbb R^m)\to\mathbb R$ be a locally bounded real linear functional, and let $\mu$ be its variation measure from unit tests on open sets. Let $\sigma:\mathbb R^n\to\mathbb R^m$ be a $\mu$-measurable field with coordinates in $L^\infty(\mu)$ representing $L$, that is,

$$
L(g)=\int_{\mathbb R^n}g\cdot\sigma\,d\mu\qquad(g\in C_c(\mathbb R^n;\mathbb R^m)).
$$

For every open $U\subseteq\mathbb R^n$ with $\mu(U)<\infty$ there is a sequence $g_k\in C_c(\mathbb R^n;\mathbb R^m)$ with

$$
\|g_k\|_\infty\le 1,\qquad \operatorname{supp}g_k\subseteq U,\qquad
g_k(x)\cdot\sigma(x)\longrightarrow |\sigma(x)|
\quad\text{for }\mu\text{-almost every }x\in U.
$$

The support is closed in $\mathbb R^n$. The norm and dot product on $\mathbb R^m$ are Euclidean. The convergence is required only on $U$, which may have zero measure.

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

- [Lusin's theorem](../../../integration/lusin-s-theorem/lusin.md)
- [Tietze extension theorem for functions into a closed interval](../../../../Topology/general-topology/tietze-extension.md)
- [Urysohn's lemma](../../../../Topology/general-topology/urysohn-lemma.md)
- [First Borel–Cantelli lemma for outer measures](../../../../Probability/foundations/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026 (PDF of 2 April 2026), [§5.2, Theorem 5.6, proof step (8), p. 129](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=132) (the sequence of supported tests for the representing field, on the open set of integration).
