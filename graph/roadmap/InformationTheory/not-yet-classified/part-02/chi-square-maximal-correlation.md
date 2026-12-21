# Pearson contraction equals squared maximal correlation

Let $p$ be a law on a finite input
alphabet and $W$ a channel to a finite output alphabet with induced law $q$. Suppose both
marginals have positive mass at every letter. A nonnegative
constant $c$ contracts Pearson divergence from this reference, meaning
$\chi^2(rW\Vert q)\le c\,\chi^2(r\Vert p)$ for every alternative input law $r$, precisely when
$\operatorname{Cov}(h(X),g(Y))^2\le c\operatorname{Var}(h(X))\operatorname{Var}(g(Y))$ for
all centered real statistics $h,g$ under $pW$. Thus the smallest contraction constant is the
smallest squared-correlation bound, including when all input or output statistics are constant.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Theorem 33.12(c) and its proof, p. 640, identify the finite-alphabet Pearson contraction coefficient with the supremum of squared correlations. This formalization gives the division-free bound for each nonnegative constant and includes zero-variance statistics. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
