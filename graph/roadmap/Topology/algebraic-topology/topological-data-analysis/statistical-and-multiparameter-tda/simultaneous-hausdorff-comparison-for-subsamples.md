# Simultaneous Hausdorff comparison for subsamples

Assume the [noiseless manifold sampling conditions](noiseless-manifold-sampling-conditions.md), including local mass regularity and $\rho>0$. Write $d_H$ for Euclidean Hausdorff distance and $S_n=\{X_1,\ldots,X_n\}$ for the sample on the $d$-dimensional support $M$. Let $1\le b_n\le n$ be integers with $b_n\to\infty$ and $b_n=o(n/\log n)$. Write $S_I=\{X_i:i\in I\}$ for an index set $I\subseteq\{1,\ldots,n\}$.

With probability tending to one, the following inequalities hold simultaneously for every $I$ of size $b_n$:

$$d_H(S_n,M)\le d_H(S_I,S_n),\qquad d_H(S_I,M)\le 2d_H(S_I,S_n).$$

## Depends on

- [Noiseless manifold sampling conditions](noiseless-manifold-sampling-conditions.md)
- [The Hausdorff metric on nonempty compact sets](../../../metric-spaces/hausdorff-distance-between-sets/metric-on-nonempty-compacts.md)

## Proof depends on

- [Hausdorff tail bound for a sample on a manifold](sample-to-manifold-tail-bound.md)
- [Packing a manifold at small scales](manifold-packing-at-small-scales.md)
- [Triangle inequality with a finite first leg](../../../metric-spaces/hausdorff-distance-between-sets/triangle-inequality.md)

## Sources

- B. T. Fasy, F. Lecci, A. Rinaldo, L. Wasserman, S. Balakrishnan, and A. Singh, [*Confidence sets for persistence diagrams*](https://arxiv.org/pdf/1303.7117v3), *The Annals of Statistics* 42 (2014), electronic reprint arXiv:1303.7117v3, §4.1, p. 11, and proof of Theorem 3, (43)–(45), pp. 25–26.
