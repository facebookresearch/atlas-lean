# Population projection components of paired ROC areas

Let $X_1,\dots,X_{n_1}$ and $Y_1,\dots,Y_{n_0}$ be independent samples of $\mathbb R^2$-valued scores from cases and controls, respectively, each i.i.d. within its cohort. Both coordinates of a vector are measured on the same subject; they need not be independent. Assume $n_1,n_0\ge 1$.

For independent draws $X$ and $Y$ with the case and control laws, use the [half-tie Mann–Whitney kernel](../../../../hypothesis-testing/rank-and-permutation-tests/mann-whitney-statistic-and-roc-area/mann-whitney-u.md)
$\psi(u,v)=\mathbf{1}_{u>v}+\tfrac12\mathbf{1}_{u=v}$. Define the vector $H(x,y)$ by
$H_r(x,y)=\psi(x_r,y_r)$ for $r\in\{1,2\}$, and set $\theta=\mathbb E[H(X,Y)]$.
For the paired samples the vector of [empirical AUCs](../../../../hypothesis-testing/rank-and-permutation-tests/mann-whitney-statistic-and-roc-area/empirical-auc-eq-mann-whitney-u.md) is

$$\widehat\theta=\frac{1}{n_1n_0}\sum_{i=1}^{n_1}\sum_{j=1}^{n_0}H(X_i,Y_j).$$

The case and control projection functions are $A(x)=\mathbb E[H(x,Y)]$ and
$B(y)=\mathbb E[H(X,y)]$. Their population covariance matrices are

$$\Sigma_{10}=\operatorname{Cov}(A(X)),\qquad \Sigma_{01}=\operatorname{Cov}(B(Y)).$$

Here $\operatorname{Cov}(W)$ denotes the matrix with entry $(r,s)$ equal to
$\operatorname{Cov}(W_r,W_s)$, including the variances on the diagonal.

## Sources

- E. R. DeLong, D. M. DeLong, and D. L. Clarke-Pearson, “Comparing the areas under two or more correlated receiver operating characteristic curves: a nonparametric approach,” [*Biometrics* 44(3) (1988), 837–845](https://doi.org/10.2307/2531595), §2, pp. 839–840: kernel, AUC vector and shared-subject cross moments (3).
- J. Xu, “On the bias in the AUC variance estimate,” [*Pattern Recognition Letters* 178 (2024), 62–68](https://pmc.ncbi.nlm.nih.gov/articles/PMC10768968/) (author manuscript), §2.1, (1)–(2), and §§3.2–3.3, (16a)–(16b), (17) and Table 2: the conditional expectations and their cross-covariances.

## Depends on

- [Mann–Whitney statistic with half ties](../../../../hypothesis-testing/rank-and-permutation-tests/mann-whitney-statistic-and-roc-area/mann-whitney-u.md)
- [Empirical AUC equals the normalized Mann–Whitney statistic](../../../../hypothesis-testing/rank-and-permutation-tests/mann-whitney-statistic-and-roc-area/empirical-auc-eq-mann-whitney-u.md)
- [Covariance matrix of a random vector](../../../../moments/variances-and-covariances/covariance-matrices/cov-matrix.md)
