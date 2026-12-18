# Confidence sets for persistence diagrams via subsampling and bootstrap

Under standard volume-regularity assumptions on a compact support $M \subset \mathbb{R}^D$, subsampling and empirical-bootstrap quantiles of the Hausdorff distance yield asymptotically valid $(1 - \alpha)$-confidence bands for persistence diagrams in bottleneck distance.

Let $P$ be a Borel probability distribution supported on a compact set $M \subset \mathbb{R}^D$ satisfying the $(a, b)$-standard volume condition $P(B(x, r)) \ge \min(a r^b, 1)$ for all $x \in M$ and $r \in (0, r_0]$. Given an i.i.d. sample $S_n = \{X_1, \dots, X_n\} \sim P^n$, let $\widehat{\mathrm{Dgm}}_n$ be the persistence diagram of the distance function $d_{S_n}$ (equivalently the [ambient Čech filtration](../persistence-stability-and-filtrations/ambient-cech-complex.md) of $S_n$) and $\mathrm{Dgm}(M)$ the persistence diagram of $d_M$. For a target miscoverage level $\alpha \in (0, 1)$, let $\hat{c}_n(\alpha)$ be the $(1 - \alpha)$-quantile of the subsampling distribution (with subsample size $b_n \to \infty$, $b_n = o(n / \log n)$) or of the empirical bootstrap distribution of $d_H(S_n^*, S_n)$. Then the bottleneck ball

$$\mathcal{C}_n = \bigl\{D : d_B(D, \widehat{\mathrm{Dgm}}_n) \le 2\,\hat{c}_n(\alpha)\bigr\}$$

(with the factor $2$ for subsampling and $1$ for direct distance-function bootstrap under the regularity hypotheses of Fasy et al., 2014) is an asymptotically valid $(1 - \alpha)$-confidence set:

$$\liminf_{n \to \infty} \mathbb{P}\bigl(\mathrm{Dgm}(M) \in \mathcal{C}_n\bigr) \ge 1 - \alpha.$$

Consequently, every bar of $\widehat{\mathrm{Dgm}}_n$ at $L_\infty$-distance strictly greater than $2\hat{c}_n(\alpha)$ from the diagonal corresponds to a genuine homological feature of $M$ with asymptotic probability at least $1 - \alpha$.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../../../Probability/foundations/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Empirical measure of a sample](../../../../Probability/large-deviations/sanov-s-theorem/sample-empirical-measure.md)
- [Canonical bootstrap coupling](../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/bootstrap-mean-clt/bootstrap-measure.md)
- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)
- [The Hausdorff metric on nonempty compact sets](../../../metric-spaces/hausdorff-distance-between-sets/metric-on-nonempty-compacts.md)
- [Ambient Čech complex of a point set in Euclidean space](../persistence-stability-and-filtrations/ambient-cech-complex.md)
- [Bottleneck distance for finite barcodes](../persistence-modules-and-barcodes/bottleneck-dist.md)
- [Bottleneck distance for q-tame persistence modules](../persistence-stability-and-filtrations/interleaving-distance-and-isometry-theorem.md)
- [Distance of a persistence bar to the diagonal](../persistence-modules-and-barcodes/dist-to-diagonal.md)

## Proof depends on

- [Homotopy equivalence of ambient Čech and alpha filtrations](../persistence-stability-and-filtrations/cech-alpha-homotopy-equivalence.md)
- [Bottleneck cost of a matching](../persistence-modules-and-barcodes/cost.md)
- [Sublevel-set persistence bottleneck stability](../persistence-stability-and-filtrations/sublevel-set-bottleneck-stability.md)
- [Hausdorff rate for a sample under a lower mass bound](hausdorff-rate-under-a-lower-mass-bound.md)
- [Hausdorff control of support diagrams](hausdorff-control-of-support-diagrams.md)
- [Subsampling radius for support diagrams](subsampling-radius-for-support-diagrams.md)

## Expansion

The statement above is an unresolved target. In particular, the cited results do not establish that the conditional quantile of $d_H(S_n^*,S_n)$ for an ordinary size-$n$ empirical resample covers the support diagram with factor $1$.

1. Distinguish the [Hausdorff sampling rate](hausdorff-rate-under-a-lower-mass-bound.md) under a lower mass bound from calibration of a data-dependent radius. Check the local mass convention and extend the [manifold subsampling bound](subsampling-radius-for-support-diagrams.md) beyond A1 and A2, or identify what additional assumptions are necessary.
2. Settle the raw Hausdorff bootstrap clause separately and resolve the two radius conventions in the statement. Fasy et al., Theorem 3, concerns subsampling without replacement. Their (37) and Theorem 12 concern [smoothed density diagrams](bootstrap-radius-for-smoothed-density-diagrams.md). Chazal et al., Theorem 12, concerns [squared distance to a measure](bootstrap-limit-for-squared-distance-to-a-measure.md). Neither smoothed target is the distance to the support.
3. Specify the diagram convention for general supports. Separate exclusion of a diagonal match at the chosen radius from the interpretation of a corresponding bar in the support filtration. Determine what this implies, if anything, about homology at radius zero.

## Sources

- B. T. Fasy, F. Lecci, A. Rinaldo, L. Wasserman, S. Balakrishnan, and A. Singh, [*Confidence sets for persistence diagrams*](https://arxiv.org/pdf/1303.7117v3), *The Annals of Statistics* 42 (2014), electronic reprint arXiv:1303.7117v3, §4, (9)–(14), pp. 9–11, for the confidence ball, diagonal criterion and manifold subsampling, and §4.4, (37) and Theorem 12, pp. 18–19, for a different bootstrap target.
- B. T. Fasy, F. Lecci, A. Rinaldo, L. Wasserman, S. Balakrishnan, and A. Singh, [Confidence sets for persistence diagrams](https://doi.org/10.1214/14-AOS1252), *The Annals of Statistics* 42 (2014), 2301–2339, original journal pagination (not read; unverified).
- F. Chazal, B. T. Fasy, F. Lecci, B. Michel, A. Rinaldo, and L. Wasserman, [*Robust topological inference: distance to a measure and kernel distance*](https://www.jmlr.org/papers/volume18/15-484/15-484.pdf), *Journal of Machine Learning Research* 18(159) (2018), §4, Theorem 12, pp. 16–17, for squared distance to a measure.
