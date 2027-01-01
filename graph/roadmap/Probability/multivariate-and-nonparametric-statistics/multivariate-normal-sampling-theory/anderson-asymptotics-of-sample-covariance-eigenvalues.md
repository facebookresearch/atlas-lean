# Anderson's asymptotic distribution of sample covariance eigenvalues

With distinct population eigenvalues and fixed dimension, the eigenvalues of a normal sample covariance matrix are asymptotically independent normals with variances $2\lambda_i^2/n$, the basis of large-sample inference in principal component analysis.

**Theorem (Anderson).** Let $X_1, \dots, X_n$ be i.i.d. $N_p(\mu, \Sigma)$, where $\Sigma$ has distinct eigenvalues $\lambda_1 > \lambda_2 > \dots > \lambda_p > 0$ with unit eigenvectors $v_1, \dots, v_p$. Let $S$ be the sample covariance with eigenvalues $l_1 > \dots > l_p$ (distinct almost surely when $n > p$) and corresponding unit eigenvectors $\hat v_1, \dots, \hat v_p$, oriented so that $\langle \hat v_i, v_i \rangle \ge 0$. Then, as $n \to \infty$ with $p$ fixed,

$$
\sqrt{n}\,(l_i - \lambda_i) \rightsquigarrow N(0, 2\lambda_i^2) \quad \text{independently over } i = 1, \dots, p,
$$

and $\sqrt{n}(\hat v_i - v_i) \rightsquigarrow N_p\bigl(0, \sum_{k \ne i} \frac{\lambda_i\lambda_k}{(\lambda_i - \lambda_k)^2} v_k v_k^\top\bigr)$, jointly normal with the eigenvalue limits and independent of them.

## Expansion

The node needs: asymptotic normality of $\sqrt n(S - \Sigma)$ by the multivariate central limit theorem, with covariance computed from normal fourth moments (Isserlis); first-order perturbation theory for simple eigenvalues and eigenvectors of symmetric matrices, i.e. differentiability of $\Sigma \mapsto (\lambda_i, v_i)$ at matrices with distinct eigenvalues with derivatives $v_i^\top E v_i$ and $\sum_{k \ne i}(\lambda_i - \lambda_k)^{-1} v_k v_k^\top E v_i$; and the delta method. In the eigenbasis of $\Sigma$ the entries on and above the diagonal of the symmetric limit of $\sqrt n(S - \Sigma)$ are independent normals, which gives the independence statements.

## Depends on

- [Hotelling's characterization of the principal axes](../../linear-models-multivariate/principal-component-analysis/rayleigh-le-of-orthogonal.md)
- [Multivariate central limit theorem](../../central-limit-theorems/multivariate-central-limit-theorem/tendsto-in-distribution-inv-sqrt-smul-su.md)

## Proof depends on

- [Hotelling's characterization of the principal axes](../../linear-models-multivariate/principal-component-analysis/rayleigh-le-of-orthogonal.md)
- [Multivariate central limit theorem](../../central-limit-theorems/multivariate-central-limit-theorem/tendsto-in-distribution-inv-sqrt-smul-su.md)
- [Delta method](../../convergence-of-measures/slutsky-s-theorem-and-the-delta-method/delta-method.md)

## Sources

- T. W. Anderson, "Asymptotic theory for principal component analysis", *The Annals of Mathematical Statistics*, 1963, Theorem 1, <https://doi.org/10.1214/aoms/1177704248>.
