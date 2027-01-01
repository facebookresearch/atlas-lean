# Vague subsequence compactness by exhaustion on ball interiors

Let $(\mu_j)_{j\ge1}$ be a sequence of positive Radon measures on $\mathbb R^n$. Suppose each compact set $K\subseteq\mathbb R^n$ has a bound of its own:

$$
\sup_{j\ge1}\mu_j(K)<\infty.
$$

There are strictly increasing indices $j_1<j_2<\cdots$ and a positive Radon measure $\mu$ on $\mathbb R^n$ such that

$$
\lim_{k\to\infty}\int f\,d\mu_{j_k}=\int f\,d\mu\qquad(f\in C_c(\mathbb R^n)).
$$

The same subsequence works for every real continuous test of compact support. Integrals use the induced Borel measures; positive means nonnegative.

## Depends on

- [Vague convergence on compactly supported tests](vague-convergence-on-compactly-supported-tests.md)
- [Regular measure](../radon-measures/regular.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Subsequence compactness for bounded masses on a compact metric space](subsequence-compactness-on-a-compact-metric-space.md)
- [Positive Riesz representation on Euclidean tests](positive-riesz-representation-on-euclidean-tests.md)

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md)
- [Subspace topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md): use the Borel sets of each closed ball as a space in its own right.
- [Locally finite measures on σ-compact pseudometrizable spaces are regular](../outer-regularity-of-lebesgue-measure/of-sigma-compact-space-of-is-locally-finite-measure.md): a finite Borel measure on a compact metric ball meets these hypotheses.
- [Integrating over a measurable subset as a space of its own](../../measures-and-countable-additivity/pullback-of-a-measure-along-a-function/integrating-over-a-measurable-subset.md): for the integrals of the restrictions to closed balls.
- [Uniqueness of a Hausdorff limit](../../../../Analysis/sequences-and-series/limits-of-real-sequences/unique-limit.md)

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026 (PDF of 2 April 2026), [§5.3, Theorem 5.15, pp. 133–135](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=136) for the statement and the bounded-mass argument in steps (1)–(5), subject to the gap in step (6); [Definition 5.12, p. 131](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=134) for the tests and [§5.2, Theorem 5.9, pp. 129–131](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=132) for representation.
- Changyu Guo, notes on *Introduction to Geometric Measure Theory*, University of Fribourg, 26 December 2018, [§2.7, Theorem 2.53, p. 25](https://homeweb.unifr.ch/wengerst/pub/GMT2019/IntroGMT.pdf#page=25) for each compact metric space separately.
