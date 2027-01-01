# Asymptotic distribution of sample canonical correlations

Sample canonical correlations of normal data are asymptotically independent normals with variances $(1 - \rho_i^2)^2/n$ when the population canonical correlations are distinct and positive.

**Theorem (Hsu).** Let $(X_k, Y_k)$, $k = 1, \dots, n$, be i.i.d. $N_{p+q}(\mu, \Sigma)$ with $\Sigma = \begin{pmatrix}\Sigma_{11} & \Sigma_{12} \\ \Sigma_{21} & \Sigma_{22}\end{pmatrix}$ positive definite, $p \le q$. The population canonical correlations $\rho_1 \ge \dots \ge \rho_p \ge 0$ are the square roots of the eigenvalues of $\Sigma_{11}^{-1}\Sigma_{12}\Sigma_{22}^{-1}\Sigma_{21}$, and the sample canonical correlations $r_1 \ge \dots \ge r_p$ are defined likewise from the sample covariance. If $1 > \rho_1 > \dots > \rho_k > 0 = \rho_{k+1} = \dots = \rho_p$, then

$$
\sqrt{n}\,(r_i - \rho_i) \rightsquigarrow N\bigl(0, (1 - \rho_i^2)^2\bigr), \qquad i = 1, \dots, k,
$$

independently, and jointly with these, $n\sum_{i=k+1}^p r_i^2 \rightsquigarrow \chi^2_{(p-k)(q-k)}$. In particular under independence of $X$ and $Y$ ($k = 0$), $n\sum_{i=1}^p r_i^2 \rightsquigarrow \chi^2_{pq}$.

## Expansion

The node needs: invariance of canonical correlations under separate nonsingular linear transformations of $X$ and $Y$, reducing to a canonical form with $\Sigma_{11} = I$, $\Sigma_{22} = I$, $\Sigma_{12} = [\operatorname{diag}(\rho), 0]$; asymptotic normality of the sample covariance blocks; perturbation theory for the simple eigenvalues of $S_{11}^{-1}S_{12}S_{22}^{-1}S_{21}$ at the canonical form, giving the delta-method variance $(1 - \rho_i^2)^2$ after normal fourth-moment calculations; and, for the zero canonical correlations, a separate analysis of the residual block, whose scaled squared singular values converge to the eigenvalues of a Wishart-type matrix with trace $\chi^2_{(p-k)(q-k)}$.

## Depends on

- [N times the squared sample correlation is asymptotically chi-square](../../statistical-estimation/bias-and-mean-squared-error-of-estimators/sample-mean-sample-variance-and-sampling-distrib/tendsto-in-distribution-mul-sample-corr.md)
- [Multivariate central limit theorem](../../central-limit-theorems/multivariate-central-limit-theorem/tendsto-in-distribution-inv-sqrt-smul-su.md)

## Proof depends on

- [N times the squared sample correlation is asymptotically chi-square](../../statistical-estimation/bias-and-mean-squared-error-of-estimators/sample-mean-sample-variance-and-sampling-distrib/tendsto-in-distribution-mul-sample-corr.md)
- [Multivariate central limit theorem](../../central-limit-theorems/multivariate-central-limit-theorem/tendsto-in-distribution-inv-sqrt-smul-su.md)
- [Delta method](../../convergence-of-measures/slutsky-s-theorem-and-the-delta-method/delta-method.md)

## Sources

- P. L. Hsu, "On the limiting distribution of the canonical correlations", *Biometrika*, 1941, Section 3, <https://doi.org/10.2307/2332248>.
- H. Hotelling, "Relations between two sets of variates", *Biometrika*, 1936, Section 3, <https://doi.org/10.2307/2333955>.
