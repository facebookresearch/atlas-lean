# Ibragimov's central limit theorem for strongly mixing sequences

Ibragimov's theorem: a stationary strongly mixing sequence with 2+delta moments and mixing coefficients summable to the power delta/(2+delta) satisfies the central limit theorem with the long-run variance.

**Theorem (Ibragimov).** Let $(X_n)_{n\ge1}$ be strictly stationary with $EX_1=0$ and $E|X_1|^{2+\delta}<\infty$ for some $\delta>0$, and strongly mixing with coefficients

$$
\alpha(n)=\sup_{k\ge1}\ \sup\Big\{|P(A\cap B)-P(A)P(B)|:A\in\sigma(X_i,i\le k),\ B\in\sigma(X_j,j\ge k+n)\Big\}
$$

satisfying $\sum_{n\ge1}\alpha(n)^{\delta/(2+\delta)}<\infty$. Then the series $\sigma^2=\operatorname{Var}X_1+2\sum_{j\ge1}\operatorname{Cov}(X_1,X_{1+j})$ converges absolutely, $\operatorname{Var}(S_n)/n\to\sigma^2$, and if $\sigma^2>0$ then $S_n/(\sigma\sqrt n)$ converges in distribution to $N(0,1)$. If $X_1$ is bounded, $\sum_n\alpha(n)<\infty$ suffices.

## Expansion

Davydov's covariance inequality $|\operatorname{Cov}(X_1,X_{1+j})|\le C\alpha(j)^{\delta/(2+\delta)}\|X_1\|_{2+\delta}^2$ gives absolute convergence of the variance series. The CLT follows from Bernstein blocks: big blocks of length $p_n\to\infty$ separated by small blocks of length $q_n=o(p_n)$; strong mixing makes the characteristic function of the sum of big blocks close to the product of the block characteristic functions (Volkonskii-Rozanov lemma), the small blocks are negligible in $L^2$, and the Lindeberg-Feller theorem applies to independent copies of the big-block sums, whose Lindeberg condition follows from the $2+\delta$ moment via a moment bound for mixing sums. Pages needed: strong mixing coefficients, Davydov's covariance inequality and the Volkonskii-Rozanov lemma.

## Depends on

- [Covariance correlation eq zero of indep Fun](../../moments/variances-and-covariances/covariance-of-random-variables/covariance-correlation-eq-zero-of-indep.md)

## Proof depends on

- [Covariance correlation eq zero of indep Fun](../../moments/variances-and-covariances/covariance-of-random-variables/covariance-correlation-eq-zero-of-indep.md)
- [Lindeberg–Feller central limit theorem](../../central-limit-theorems/lindeberg-feller-central-limit-theorem/lindeberg-feller-clt-triangular.md)

## Sources

- I. A. Ibragimov, Some limit theorems for stationary processes, Theory of Probability and Its Applications 7(4) (1962), 349-382, main theorems, <https://doi.org/10.1137/1107036>
- F. Merlevède, M. Peligrad and S. Utev, Recent advances in invariance principles for stationary sequences, Probability Surveys 3 (2006), 1-36, Sections 2-4, <https://doi.org/10.1214/154957806100000202>
