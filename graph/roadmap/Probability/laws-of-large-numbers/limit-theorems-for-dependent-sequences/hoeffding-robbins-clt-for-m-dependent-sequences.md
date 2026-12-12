# Hoeffding-Robbins central limit theorem for m-dependent sequences

Partial sums of a stationary m-dependent sequence with finite variance satisfy the central limit theorem with variance given by the finite sum of the autocovariances up to lag m.

**Theorem (Hoeffding and Robbins).** Let $m\ge0$ and let $(X_n)_{n\ge1}$ be strictly stationary and $m$-dependent: for every $k$, the families $(X_i)_{i\le k}$ and $(X_j)_{j>k+m}$ are independent. Suppose $EX_1=0$ and $EX_1^2<\infty$, and let

$$
\sigma^2=\operatorname{Var}X_1+2\sum_{j=1}^{m}\operatorname{Cov}(X_1,X_{1+j}).
$$

Then $S_n/\sqrt n$ converges in distribution to $N(0,\sigma^2)$ (the point mass at $0$ if $\sigma^2=0$), where $S_n=X_1+\dots+X_n$.

## Expansion

Bernstein's big-block/small-block method: split $\{1,\dots,n\}$ into alternating blocks of lengths $p_n\to\infty$ and $m$, with $p_n=o(n)$; the big blocks are independent by $m$-dependence, and the small blocks contribute $o(\sqrt n)$ in $L^2$. The Lindeberg-Feller theorem applies to the independent big-block sums, whose variances sum to $n\sigma^2+o(n)$ by stationarity; if $\sigma^2=0$ use Chebyshev directly. Pages needed: $m$-dependence as a definition and the block decomposition lemma.

## Depends on

- [Lindeberg–Feller central limit theorem](../../central-limit-theorems/lindeberg-feller-central-limit-theorem/lindeberg-feller-clt-triangular.md)
- [Covariance correlation eq zero of indep Fun](../../moments/variances-and-covariances/covariance-of-random-variables/covariance-correlation-eq-zero-of-indep.md)

## Proof depends on

- [Lindeberg–Feller central limit theorem](../../central-limit-theorems/lindeberg-feller-central-limit-theorem/lindeberg-feller-clt-triangular.md)
- [Covariance correlation eq zero of indep Fun](../../moments/variances-and-covariances/covariance-of-random-variables/covariance-correlation-eq-zero-of-indep.md)

## Sources

- W. Hoeffding and H. Robbins, The central limit theorem for dependent random variables, Duke Mathematical Journal 15(3) (1948), 773-780, main theorem, <https://doi.org/10.1215/S0012-7094-48-01568-3>
