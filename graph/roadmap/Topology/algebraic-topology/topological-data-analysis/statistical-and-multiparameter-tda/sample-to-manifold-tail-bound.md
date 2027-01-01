# Hausdorff tail bound for a sample on a manifold

Assume the [noiseless manifold sampling conditions](noiseless-manifold-sampling-conditions.md), including local mass regularity and $\rho>0$. Write $d_H$ for Euclidean Hausdorff distance and $S_n=\{X_1,\ldots,X_n\}$ for the sample on the $d$-dimensional support $M$. For all sufficiently large $n$,

$$\Pr\left\{d_H(S_n,M)>\left(\frac{4\log n}{\rho n}\right)^{1/d}\right\}\le\frac{2^{d-1}}{n\log n}.$$

## Depends on

- [Noiseless manifold sampling conditions](noiseless-manifold-sampling-conditions.md)
- [The Hausdorff metric on nonempty compact sets](../../../metric-spaces/hausdorff-distance-between-sets/metric-on-nonempty-compacts.md)

## Proof depends on

- [Finite additivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-bi-union-finset.md)
- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md): the chance that a sample misses a ball.
- [Linear lower bound for the exponential](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md)
- [Extended Hausdorff distance](../../../metric-spaces/hausdorff-distance-between-sets/extended-distance.md): the two one-sided errors.
- [The support of a measure on a hereditarily Lindelöf space is conull](../../../../MeasureTheory/measures/regular-measures/support-membership-by-positive-mass-in-every-nei/support-of-a-measure-is-conull.md): the sample lies on $M$ almost surely.

## Sources

- B. T. Fasy, F. Lecci, A. Rinaldo, L. Wasserman, S. Balakrishnan, and A. Singh, [*Confidence sets for persistence diagrams*](https://arxiv.org/pdf/1303.7117v3), *The Annals of Statistics* 42 (2014), electronic reprint arXiv:1303.7117v3, §4.2, Lemma 4, (15)–(16) and the first remark, p. 12, and proof, pp. 27–28.
