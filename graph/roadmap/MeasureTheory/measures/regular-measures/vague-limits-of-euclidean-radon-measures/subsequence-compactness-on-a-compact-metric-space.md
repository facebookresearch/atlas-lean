# Subsequence compactness for bounded masses on a compact metric space

Let $K$ be a compact metric space. Suppose $(\nu_j)_{j\ge1}$ is a sequence of positive Radon measures on $K$ with $\sup_j\nu_j(K)<\infty$. Use their Borel measures; positive means nonnegative, including the zero measure.

There are strictly increasing positive integers $j_1<j_2<\cdots$ and a positive Radon measure $\nu$ on $K$ such that

$$
\lim_{k\to\infty}\int_K f\,d\nu_{j_k}=\int_K f\,d\nu
\qquad\text{for every real continuous }f:K\to\mathbb R.
$$

## Depends on

- [Compact space](../../../../Topology/topological-spaces/compact-space.md)
- [Regular measure](../radon-measures/regular.md)
- [Borel σ-algebra](../../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Bochner integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Countable dense tests on a compact metric space](countable-dense-tests-on-a-compact-metric-space.md)
- [Positive bounded integration functional on compact continuous functions](../../../integration/compact-riesz-representations/continuous-integral-positive.md)
- [Sequences in a compact set have convergent subsequences](../../../../Topology/topological-spaces/tendsto-subseq.md)
- [Cauchy criterion for convergence on the real line](../../../../Analysis/sequences-and-series/limits-of-real-sequences/cauchy-convergence.md)
- [Regularity of the positive compact Riesz measure](../../../integration/compact-riesz-representations/continuous-riesz-measure-regular.md)
- [Continuous integral representation of a positive compact functional](../../../integration/compact-riesz-representations/integral-continuous-riesz-measure.md)

## Expansion

Separate simultaneous extraction on the countable dense family from the extension to all tests. Use nested subsequences of bounded real integrals, checking that the diagonal has strictly increasing original indices and is eventually a subsequence of every row. Record the uniform mass estimate for differences of tests and the positivity and linearity of the limit functional before applying compact Riesz representation.

## Sources

- Changyu Guo, notes on *Introduction to Geometric Measure Theory*, University of Fribourg, 26 December 2018, [§2.7, Theorem 2.53, p. 25](https://homeweb.unifr.ch/wengerst/pub/GMT2019/IntroGMT.pdf#page=25) for the measure statement and [Theorem 2.51 and proof, pp. 23–24](https://homeweb.unifr.ch/wengerst/pub/GMT2019/IntroGMT.pdf#page=23) for diagonal extraction and extension from a dense set.
