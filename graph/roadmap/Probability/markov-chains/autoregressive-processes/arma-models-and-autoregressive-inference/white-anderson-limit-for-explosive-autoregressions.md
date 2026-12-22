# White–Anderson limit theorem for explosive autoregressions

In an explosive first-order autoregression the least squares estimator converges at geometric rate; with Gaussian noise its normalized error has a standard Cauchy limit, and in general the limit is a ratio of independent copies of a noise series.

**Theorem (White; Anderson).** Let $X_0 = 0$ and $X_t = \beta X_{t-1} + Z_t$ for $t \ge 1$, where $|\beta| > 1$ and $(Z_t)$ are i.i.d. with mean zero and finite variance $\sigma^2 > 0$. Let $U = \sum_{s=1}^\infty \beta^{-s} Z_s$ and assume $\mathbb{P}(U = 0) = 0$ (true for instance if $Z_1$ has an atomless law). Let $\hat\beta_n = \sum_{t=1}^n X_t X_{t-1} / \sum_{t=1}^n X_{t-1}^2$ when the denominator is positive and $\hat\beta_n = 0$ otherwise (an event whose probability tends to zero because $P(U = 0) = 0$). Then

$$
\frac{\beta^n}{\beta^2 - 1}\, (\hat\beta_n - \beta) \rightsquigarrow \frac{U'}{U},
$$

where $U'$ is an independent copy of $U$. If the $Z_t$ are $N(0, \sigma^2)$, then $U$ and $U'$ are independent centred normals with equal variances, so the limit is the standard Cauchy distribution, and by its symmetry the same limit holds with $\beta^n$ replaced by $|\beta|^n$.

## Expansion

The node needs: $\beta^{-t}X_t = \sum_{s=1}^t \beta^{-s}Z_s \to U$ almost surely and in $L^2$; the denominator asymptotics $\beta^{-2n}\sum_{t \le n} X_{t-1}^2 \to U^2/(\beta^2 - 1)$ almost surely; the numerator $\sum_t X_{t-1}Z_t \approx U\sum_{t \le n}\beta^{t-1}Z_t = U\beta^{n-1}V_n$ with $V_n = \sum_{j=0}^{n-1}\beta^{-j}Z_{n-j}$, so $\beta^{-n}\sum_t X_{t-1}Z_t \approx U\,\beta^{-1}V_n$, where $\beta^{-1}V_n$ has the same law as $\sum_{s=1}^n\beta^{-s}Z_s$ and is asymptotically independent of $U$ (they depend on early and late innovations respectively); hence $(\beta^{-1}V_n, U) \rightsquigarrow (U', U)$ with independent copies, and the ratio gives the limit. With $|\beta|^n$ instead of $\beta^n$ and $\beta < -1$ the sign alternates with the parity of $n$, so for asymmetric limits no full-sequence limit exists; this is why the signed normalization is used.

## Depends on

- [Autocovariance of the causal AR(1) process](../autocovariance-of-a-causal-ar1-process.md)

## Proof depends on

- [Autocovariance of the causal AR(1) process](../autocovariance-of-a-causal-ar1-process.md)

## Sources

- J. S. White, "The limiting distribution of the serial correlation coefficient in the explosive case", *The Annals of Mathematical Statistics*, 1958, Theorem, <https://doi.org/10.1214/aoms/1177706450>.
- T. W. Anderson, "On asymptotic distributions of estimates of parameters of stochastic difference equations", *The Annals of Mathematical Statistics*, 1959, Theorem 2.3, <https://doi.org/10.1214/aoms/1177706198>.
