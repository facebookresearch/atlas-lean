# Schramm–Steif revealment bound for a Fourier level

Let $I$ be a nonempty finite index set, let $X$ be uniform on $\{0,1\}^I$, and let $f:\{0,1\}^I\to\mathbb R$. A randomized decision algorithm has a seed independent of $X$. Both the decision to stop and the choice of the next query use only the seed and the values already read. Suppose its terminal transcript determines $f(X)$. Write $J$ for the set of queried coordinates and $\delta=\max_{i\in I}\mathbb P(i\in J)$, with probability over both input and seed. For every integer $k\ge1$,

$$\sum_{|S|=k}\widehat f(S)^2\le k\delta\,\mathbb E[f(X)^2],$$

where the coefficients use the uniform Walsh basis $\chi_S(x)=\prod_{i\in S}(-1)^{x_i}$.

## Depends on

- [Walsh–Fourier coefficients](../../../Combinatorics/boolean-functions/influence-sensitivity-and-noise-stability/kahn-kalai-linial-inequality/walsh-fourier-analysis-on-the-uniform-cube-and-t/khc-fourier-coeff.md)

## Proof depends on

- [Fourier inversion on the Boolean cube](../../../Combinatorics/boolean-functions/influence-sensitivity-and-noise-stability/kahn-kalai-linial-inequality/walsh-fourier-analysis-on-the-uniform-cube-and-t/khc-fourier-expansion.md)
- [Parseval's identity on the Boolean cube](../../../Combinatorics/boolean-functions/influence-sensitivity-and-noise-stability/kahn-kalai-linial-inequality/walsh-fourier-analysis-on-the-uniform-cube-and-t/khc-parseval.md)

## Proof sketch

Take $g$ to be the degree-$k$ part of $f$. Conditional on the transcript and seed, the unqueried bits are still independent and fair: the set of inputs yielding that transcript for the fixed seed is specified by its queried values. Substitute the revealed values in $g$ and call the resulting random function $g_J$ on a fresh cube. Its constant coefficient is the conditional expectation of $g(X)$, and $\mathbb E\|g_J\|_2^2=\|g\|_2^2$. A degree-$k$ coefficient of $g_J$ equals $\widehat g(S)$ if $S$ misses $J$ and is zero otherwise. This statement uses homogeneity of $g$; it is not true if terms above degree $k$ can contribute to that coefficient.

By Parseval, the expected square of the constant coefficient is at most $\sum_{|S|=k}\widehat g(S)^2\mathbb P(S\cap J\ne\varnothing)\le k\delta\|g\|_2^2$. As $f(X)$ is determined by the transcript, orthogonality gives $\|g\|_2^2=\mathbb E[f(X)\widehat g_J(\varnothing)]$. Apply Cauchy–Schwarz and, if $\|g\|_2>0$, divide by $\|g\|_2$ and square.

## Sources

- O. Schramm and J. E. Steif, [*Quantitative noise sensitivity and exceptional times for percolation*](https://doi.org/10.4007/annals.2010.171.619), Ann. of Math. (2) 171 (2010), 619–672, Theorem 1.8, §2.2 and equations (2.2)–(2.3); [arXiv:math/0504586](https://arxiv.org/abs/math/0504586).
