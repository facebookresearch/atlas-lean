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

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md)
- [Subsequence compactness for bounded masses on a compact metric space](subsequence-compactness-on-a-compact-metric-space.md)
- [Uniqueness of a Hausdorff limit](../../../../Analysis/sequences-and-series/limits-of-real-sequences/unique-limit.md)
- [Positive Riesz representation on Euclidean tests](positive-riesz-representation-on-euclidean-tests.md)

## Expansion

- Supply a single diagonal subsequence for the restrictions to the compact closed balls $K_m=\{x:|x|\le m\}$, $m=1,2,\ldots$, with each row converging against all real continuous tests on $K_m$.
- Repair the exhaustion in Kinnunen, Theorem 5.15, p. 135, step (6). A limit of restrictions to an open ball may charge its boundary, and the printed differences of successive balls are in reverse order. Establish agreement of the limiting integrals on tests compactly supported inside the smaller ball, without asserting equality on its boundary.
- Define the global functional on compactly supported tests, checking independence of the ball, linearity and positivity. Represent it by a Radon measure and identify all test limits along the single subsequence.

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026 (PDF of 2 April 2026), [§5.3, Theorem 5.15, pp. 133–135](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=136) for the statement and the bounded-mass argument in steps (1)–(5), subject to the gap in step (6) above; [Definition 5.12, p. 131](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=134) for the tests and [§5.2, Theorem 5.9, pp. 129–131](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=132) for representation.
- Changyu Guo, notes on *Introduction to Geometric Measure Theory*, University of Fribourg, 26 December 2018, [§2.7, Theorem 2.53, p. 25](https://homeweb.unifr.ch/wengerst/pub/GMT2019/IntroGMT.pdf#page=25) for each compact metric space separately.
