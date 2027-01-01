# Uniform error of subsample tails against the support

Assume the [noiseless manifold sampling conditions](noiseless-manifold-sampling-conditions.md), including local mass regularity and $\rho>0$. Write $d_H$ for Euclidean Hausdorff distance and $S_n=\{X_1,\ldots,X_n\}$ for the sample on the $d$-dimensional support $M$. Let $b=b_n$ be integers with $1\le b\le n$, $b\to\infty$ and $b=o(n/\log n)$. For each $b$-element subset $I$ of $\{1,\ldots,n\}$ put $S_I=\{X_i:i\in I\}$. Define

$$\widetilde L_b(t)=\binom{n}{b}^{-1}\sum_{|I|=b}\mathbf 1\{d_H(S_I,M)>t\},\qquad J_b(t)=\Pr\{d_H(S_b,M)>t\},$$

where $J_b$ uses the unconditional law of a sample of size $b$. Then

$$\mathbb E\left[\sup_{t>0}|\widetilde L_b(t)-J_b(t)|\right]=O\left((b/n)^{1/4}\right).$$

## Depends on

- [Noiseless manifold sampling conditions](noiseless-manifold-sampling-conditions.md)
- [The Hausdorff metric on nonempty compact sets](../../../metric-spaces/hausdorff-distance-between-sets/metric-on-nonempty-compacts.md)

## Proof depends on

- [Dvoretzky–Kiefer–Wolfowitz inequality with Massart's constant](../../../../Probability/nonparametric-survival/glivenko-cantelli-theorem/measure-exists-abs-empirical-cdf-sub-gt.md): apply it to $\lfloor n/b\rfloor$ disjoint blocks of $b$ observations.
- [I Indep bi Sup of pairwise disjoint](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-bi-sup-of-pairwise-disjoint.md): the distances of disjoint blocks to $M$ are independent, since each is a measurable function of its block.
- [Triangle inequality with a finite first leg](../../../metric-spaces/hausdorff-distance-between-sets/triangle-inequality.md): $d_H(S_I,M)$ is a continuous function of the observations.
- [The uniform deviation of an empirical distribution function is a supremum over the rationals](../../../../Probability/nonparametric-survival/glivenko-cantelli-theorem/uniform-deviation-eq-i-sup-rat.md)
- [Measurability of the uniform deviation event](../../../../Probability/nonparametric-survival/glivenko-cantelli-theorem/measurable-set-uniform-deviation.md)
- [The integral from upper level sets](../../../../MeasureTheory/integration/layer-cake-formula/integral-from-upper-level-sets.md): to pass from the tail bound for one family of blocks to its expected uniform error.
- [Evaluation of the Gaussian integral on the real line](../../../../Analysis/real-functions/integration/evaluations-of-definite-and-improper-integrals/one-dimensional-gaussian-integrals/evaluation-of-the-gaussian-integral-on-the-real.md)

## Sources

- B. T. Fasy, F. Lecci, A. Rinaldo, L. Wasserman, S. Balakrishnan, and A. Singh, [*Confidence sets for persistence diagrams*](https://arxiv.org/pdf/1303.7117v3), *The Annals of Statistics* 42 (2014), electronic reprint arXiv:1303.7117v3, proof of Theorem 3, definition of the subsample tail and (47)–(48), pp. 26–27. The proof of (47) cites Lemma A.2 of Romano and Shaikh for a uniform subsampling inequality (not read; unverified).
