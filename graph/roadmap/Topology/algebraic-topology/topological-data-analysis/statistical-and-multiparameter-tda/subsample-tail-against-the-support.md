# Uniform error of subsample tails against the support

Assume the [noiseless manifold sampling conditions](noiseless-manifold-sampling-conditions.md), including local mass regularity and $\rho>0$. Write $d_H$ for Euclidean Hausdorff distance and $S_n=\{X_1,\ldots,X_n\}$ for the sample on the $d$-dimensional support $M$. Let $b=b_n$ be integers with $1\le b\le n$, $b\to\infty$ and $b=o(n/\log n)$. For each $b$-element subset $I$ of $\{1,\ldots,n\}$ put $S_I=\{X_i:i\in I\}$. Define

$$\widetilde L_b(t)=\binom{n}{b}^{-1}\sum_{|I|=b}\mathbf 1\{d_H(S_I,M)>t\},\qquad J_b(t)=\Pr\{d_H(S_b,M)>t\},$$

where $J_b$ uses the unconditional law of a sample of size $b$. Then

$$\mathbb E\left[\sup_{t>0}|\widetilde L_b(t)-J_b(t)|\right]=O\left((b/n)^{1/4}\right).$$

## Depends on

- [Noiseless manifold sampling conditions](noiseless-manifold-sampling-conditions.md)
- [The Hausdorff metric on nonempty compact sets](../../../metric-spaces/hausdorff-distance-between-sets/metric-on-nonempty-compacts.md)

## Expansion

Supply the uniform subsampling inequality cited as Lemma A.2 of Romano and Shaikh in the proof of (47). Separate its probability bound from the expectation estimate.

## Sources

- B. T. Fasy, F. Lecci, A. Rinaldo, L. Wasserman, S. Balakrishnan, and A. Singh, [*Confidence sets for persistence diagrams*](https://arxiv.org/pdf/1303.7117v3), *The Annals of Statistics* 42 (2014), electronic reprint arXiv:1303.7117v3, proof of Theorem 3, definition of the subsample tail and (47)–(48), pp. 26–27.
