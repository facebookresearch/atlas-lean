# Confidence sets for persistence diagrams via subsampling and bootstrap

Let $P$ be a Borel probability law with compact support $M\subset\mathbb R^D$. Let $S_n=\{X_1,\ldots,X_n\}$ come from independent observations of law $P$. Use the distance functions of $S_n$ and $M$ on a common closed cube containing $M$, with diagrams $D_n,D_M$ in one degree over a field. Use the ambient offsets for the Čech interpretation, with the comparison to the cube specified below. For $0<\alpha<1$ the coverage target at radius $r_n$ is

$$\liminf_{n\to\infty}\Pr\{d_B(D_n,D_M)\le r_n\}\ge1-\alpha.$$

- **Manifold subsampling.** Under the [noiseless manifold conditions](noiseless-manifold-sampling-conditions.md) including $\rho>0$, take $r_n=2q_n$, where $q_n$ is the $(1-\alpha)$-quantile of $d_H(S_I,S_n)$ for a uniform subset $I$ of $b_n$ indices without replacement, $S_I=\{X_i:i\in I\}$, $b_n\to\infty$ and $b_n=o(n/\log n)$. The [subsampling bound](subsampling-radius-for-support-diagrams.md) gives this coverage.
- **Unresolved general-support question.** Does the same subsampling choice work assuming only $P(B(x,r))\ge\min(1,ar^b)$ for $x\in M$ and $0<r\le r_0$, with open balls and $a,b,r_0>0$?
- **Unresolved ordinary bootstrap question.** Under that lower mass condition, does coverage hold with $r_n=q_n^*$, the conditional $(1-\alpha)$-quantile of $d_H(S_n^*,S_n)$ for $n$ independent empirical draws given the sample? No factor two is included in this question.

For either quantile use the least threshold with upper tail at most $\alpha$. On $d_B(D_n,D_M)\le r_n$, each observed point at $L^\infty$-distance strictly greater than $r_n$ from the diagonal has an off-diagonal match in the target offset diagram within $r_n$. This is a statement about the filtration, not a guarantee of a class at radius zero.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Empirical measure of a sample](../../../../Probability/large-deviations/sanov-s-theorem/sample-empirical-measure.md)
- [Canonical bootstrap coupling](../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/bootstrap-mean-clt/bootstrap-measure.md)
- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)
- [The Hausdorff metric on nonempty compact sets](../../../metric-spaces/hausdorff-distance-between-sets/metric-on-nonempty-compacts.md)
- [Ambient Čech complex of a point set in Euclidean space](../persistence-stability-and-filtrations/ambient-cech-complex.md)
- [Bottleneck distance for finite barcodes](../persistence-modules-and-barcodes/bottleneck-dist.md)
- [Bottleneck distance for q-tame persistence modules](../persistence-stability-and-filtrations/interleaving-distance-and-isometry-theorem.md)
- [Distance of a persistence bar to the diagonal](../persistence-modules-and-barcodes/dist-to-diagonal.md)
- [Noiseless manifold sampling conditions](noiseless-manifold-sampling-conditions.md)

## Proof depends on

- [Finite rank between distinct sublevels](finite-rank-between-sublevels.md)
- [The convex projection is 1-Lipschitz](../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/lipschitz-with-convex-projection.md)
- [Homotopy invariance with coefficients](../../homology-cohomology/singular-homology/relative-homology-coefficients-homotopy-invariance.md)
- [Homotopy equivalence of ambient Čech and alpha filtrations](../persistence-stability-and-filtrations/cech-alpha-homotopy-equivalence.md)
- [Bottleneck cost of a matching](../persistence-modules-and-barcodes/cost.md)
- [Sublevel-set persistence bottleneck stability](../persistence-stability-and-filtrations/sublevel-set-bottleneck-stability.md)
- [Hausdorff rate for a sample under a lower mass bound](hausdorff-rate-under-a-lower-mass-bound.md)
- [Hausdorff control of support diagrams](hausdorff-control-of-support-diagrams.md)
- [Subsampling radius for support diagrams](subsampling-radius-for-support-diagrams.md)

## Expansion

Compare the ambient offsets with their intersections with the cube by projecting onto the cube and checking the straight-line homotopy at every scale. Use the ambient Čech comparison for the finite sample only. Establish q-tameness before using stability and justify attainment of the matching cost for the locally finite diagrams.

Settle the two unresolved questions separately. A [sampling rate](hausdorff-rate-under-a-lower-mass-bound.md) alone does not calibrate a random radius. Neither the [smoothed density](bootstrap-radius-for-smoothed-density-diagrams.md) nor the [squared distance to a measure](bootstrap-limit-for-squared-distance-to-a-measure.md) is the raw support distance.

## Sources

- B. T. Fasy, F. Lecci, A. Rinaldo, L. Wasserman, S. Balakrishnan, and A. Singh, [*Confidence sets for persistence diagrams*](https://arxiv.org/pdf/1303.7117v3), *The Annals of Statistics* 42 (2014), electronic reprint arXiv:1303.7117v3, §4, (9)–(14), pp. 9–11, for the confidence ball, diagonal criterion and manifold subsampling, and §4.4, (37) and Theorem 12, pp. 18–19, for a different bootstrap target.
- B. T. Fasy, F. Lecci, A. Rinaldo, L. Wasserman, S. Balakrishnan, and A. Singh, [Confidence sets for persistence diagrams](https://doi.org/10.1214/14-AOS1252), *The Annals of Statistics* 42 (2014), 2301–2339, original journal pagination (not read; unverified).
- F. Chazal, B. T. Fasy, F. Lecci, B. Michel, A. Rinaldo, and L. Wasserman, [*Robust topological inference: distance to a measure and kernel distance*](https://www.jmlr.org/papers/volume18/15-484/15-484.pdf), *Journal of Machine Learning Research* 18(159) (2018), §4, Theorem 12, pp. 16–17, for squared distance to a measure.
- F. Chazal, V. de Silva, M. Glisse, and S. Oudot, [*The structure and stability of persistence modules*](https://arxiv.org/pdf/1207.3674v3), arXiv:1207.3674v3 (2013), Theorem 2.22, p. 36, the matching definition on p. 53, and Theorem 4.10, pp. 57–58, for locally finite diagrams.
