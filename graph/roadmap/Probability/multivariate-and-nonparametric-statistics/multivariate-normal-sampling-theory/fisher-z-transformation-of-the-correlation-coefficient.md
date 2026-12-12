# Fisher's z-transformation of the sample correlation coefficient

The inverse hyperbolic tangent of the sample correlation coefficient of bivariate normal data is approximately normal with variance $1/(n-3)$ whatever the true correlation, which makes intervals and tests for $\rho$ simple.

**Theorem (Fisher).** Let $(X_k, Y_k)$, $k = 1, \dots, n$ with $n \ge 4$, be i.i.d. bivariate normal with correlation $\rho \in (-1, 1)$, and let $r$ be the sample correlation coefficient (defined almost surely). Then, as $n \to \infty$,

$$
\sqrt{n}\,(r - \rho) \rightsquigarrow N\bigl(0, (1 - \rho^2)^2\bigr),
$$

and the transformation $z = \operatorname{artanh}(r) = \tfrac12\log\frac{1 + r}{1 - r}$ is variance stabilizing:

$$
\sqrt{n - 3}\,\bigl(\operatorname{artanh}(r) - \operatorname{artanh}(\rho)\bigr) \rightsquigarrow N(0, 1), \qquad \mathbb{E}\operatorname{artanh}(r) = \operatorname{artanh}(\rho) + \frac{\rho}{2(n-1)} + O(n^{-2}).
$$

The exact density of $r$ depends only on $\rho$ and $n$ and is given by Fisher's series formula.

## Expansion

The node needs: invariance of $r$ under separate affine maps of $X$ and $Y$ with positive scale factors (a negative factor flips the sign of $r$), reducing to standardized variables; the multivariate central limit theorem for the second sample moments with normal fourth moments; the delta method for $r$ as a smooth function of these moments, giving variance $(1 - \rho^2)^2$; and the delta method for $\operatorname{artanh}$, whose derivative $1/(1 - \rho^2)$ cancels the dependence on $\rho$. The bias and the $n - 3$ refinement come from second-order expansions of the moments of $r$ (or of Fisher's exact density).

## Depends on

- [N times the squared sample correlation is asymptotically chi-square](../../statistical-estimation/bias-and-mean-squared-error-of-estimators/sample-mean-sample-variance-and-sampling-distrib/tendsto-in-distribution-mul-sample-corr.md)
- [Delta method](../../convergence-of-measures/slutsky-s-theorem-and-the-delta-method/delta-method.md)

## Proof depends on

- [N times the squared sample correlation is asymptotically chi-square](../../statistical-estimation/bias-and-mean-squared-error-of-estimators/sample-mean-sample-variance-and-sampling-distrib/tendsto-in-distribution-mul-sample-corr.md)
- [Delta method](../../convergence-of-measures/slutsky-s-theorem-and-the-delta-method/delta-method.md)
- [Multivariate central limit theorem](../../central-limit-theorems/multivariate-central-limit-theorem/tendsto-in-distribution-inv-sqrt-smul-su.md)

## Sources

- R. A. Fisher, "Frequency distribution of the values of the correlation coefficient in samples from an indefinitely large population", *Biometrika*, 1915, Sections 2 and 6, <https://doi.org/10.2307/2331838>.
