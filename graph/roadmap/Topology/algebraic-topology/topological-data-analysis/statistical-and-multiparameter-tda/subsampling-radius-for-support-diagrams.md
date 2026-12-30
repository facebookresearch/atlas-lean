# Subsampling radius for support diagrams

Assume the [noiseless manifold sampling conditions](noiseless-manifold-sampling-conditions.md), including local mass regularity and $\rho>0$. Write $d_H$ for Euclidean Hausdorff distance and $S_n=\{X_1,\ldots,X_n\}$ for the sample on the $d$-dimensional support $M$. Fix $0<\alpha<1$. For integers $1\le b=b_n\le n$ with $b_n\to\infty$ and $b_n=o(n/\log n)$, take every $b$-element subset $I$ of $\{1,\ldots,n\}$. Put $S_I=\{X_i:i\in I\}$ and define

$$L_b(t)=\binom{n}{b}^{-1}\sum_{|I|=b}\mathbf 1\{d_H(S_I,S_n)>t\},\qquad c_b=2\inf\{t\ge0:L_b(t)\le\alpha\}.$$

Let $D_A$ denote the persistence diagram of the sublevel sets of the Euclidean distance to $A$ on a common compact finitely triangulable domain containing $M$, in a fixed degree over a field. For all sufficiently large $n$, the bottleneck and Hausdorff distances satisfy

$$\Pr\{d_B(D_{S_n},D_M)>c_b\}\le\Pr\{d_H(S_n,M)>c_b\}\le\alpha+O\left((b/n)^{1/4}\right).$$

## Depends on

- [Noiseless manifold sampling conditions](noiseless-manifold-sampling-conditions.md)
- [The Hausdorff metric on nonempty compact sets](../../../metric-spaces/hausdorff-distance-between-sets/metric-on-nonempty-compacts.md)
- [Bottleneck distance for q-tame persistence modules](../persistence-stability-and-filtrations/interleaving-distance-and-isometry-theorem.md)
- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)

## Proof depends on

- [Finite rank between distinct sublevels](finite-rank-between-sublevels.md)
- [Sublevel-set persistence bottleneck stability](../persistence-stability-and-filtrations/sublevel-set-bottleneck-stability.md)
- [Hausdorff control of support diagrams](hausdorff-control-of-support-diagrams.md)
- [Hausdorff tail bound for a sample on a manifold](sample-to-manifold-tail-bound.md)
- [Finiteness for bounded nonempty sets](../../../metric-spaces/hausdorff-distance-between-sets/finite-distance.md)
- [Triangle inequality with a finite first leg](../../../metric-spaces/hausdorff-distance-between-sets/triangle-inequality.md)
- [Simultaneous Hausdorff comparison for subsamples](simultaneous-hausdorff-comparison-for-subsamples.md)
- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)
- [Uniform error of subsample tails against the support](subsample-tail-against-the-support.md)
- [Markov's inequality](../../../../Probability/stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)
- [Empirical measure of a sample](../../../../Probability/large-deviations/sanov-s-theorem/sample-empirical-measure.md)
- [The quantile function as a generalized inverse of the cdf](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile-le-iff.md)

## Expansion

No sampling law satisfies the stated local mass regularity. The lower bound on $|\rho_x'(t)|$ near zero forces $\rho_x'(0+)\ne 0$ at every $x\in M$. But on this boundaryless manifold, averages of $\rho_x(t)$ against smooth test functions with respect to manifold volume have no linear term at zero. Under the uniform derivative bound, $\rho_x'(0+)$ must therefore vanish almost everywhere for that volume.

Restate the mass hypotheses without the derivative lower bound. A sufficient replacement is $a r^d\le P(\overline B(x,r))\le A r^d$ for every $x\in M$ and $0<r<r_0$, with fixed $0<a\le A<\infty$ and $r_0>0$. The manifold tail bound, simultaneous comparison and uniform subsample tail estimate above all assume the same impossible condition. The revised statement needs prerequisites valid without it, such as the [Hausdorff rate under a lower mass bound](hausdorff-rate-under-a-lower-mass-bound.md).

## Sources

- B. T. Fasy, F. Lecci, A. Rinaldo, L. Wasserman, S. Balakrishnan, and A. Singh, [*Confidence sets for persistence diagrams*](https://arxiv.org/pdf/1303.7117v3), *The Annals of Statistics* 42 (2014), electronic reprint arXiv:1303.7117v3, §3, pp. 8–9, §4, (9)–(14) and Theorem 3, pp. 9–11, and proof, (43)–(48), pp. 25–27.
