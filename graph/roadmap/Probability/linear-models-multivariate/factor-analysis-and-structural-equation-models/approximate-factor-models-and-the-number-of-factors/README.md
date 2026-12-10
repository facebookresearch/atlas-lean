# Approximate factor models and the number of factors

In a large panel $X_{it} = \lambda_i^{0\prime} F_t^0 + e_{it}$ whose errors may be weakly correlated across units and over time, the number of factors is chosen by minimizing the average squared residual of the principal-components fit plus a penalty that depends on both the number of units and the number of periods.

## Idea

Classical factor analysis treats the number of series $N$ as fixed, so that the $N \times N$ covariance matrix can be estimated; when $N$ and $T$ are both large the sample covariance matrix has rank at most $\min\{N, T\}$ and that route is not available. The panel criteria instead fit $k$ factors by principal components and trade the fit $V(k, \hat F^k)$ against a penalty $k \, g(N, T)$ that depends on both the number of units and the number of periods.

## Statements

- [Approximate factor model](approximate-factor-model.md)
- [Principal-components estimator of the factors](principal-components-factor-estimator.md): the estimator and its average squared residual
- [Panel criteria for the number of factors](panel-criteria-for-the-number-of-factors.md): the $PC$ and $IC$ criteria

## Sources

- J. Bai and S. Ng, "Determining the number of factors in approximate factor models", *Econometrica* 70(1):191–221, 2002, <https://doi.org/10.1111/1468-0262.00273>, Sections 2–5.
