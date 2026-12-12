# Panel criteria for the number of factors

In the [approximate factor model](approximate-factor-model.md), with $V(k, \hat F^k)$ the average squared residual of the [principal-components estimator](principal-components-factor-estimator.md) with $k$ factors, let $C_{NT} = \min\{\sqrt{N}, \sqrt{T}\}$, let $g(N, T)$ be a penalty and $k_{\max}$ a bounded integer with $r \le k_{\max}$. The *panel criteria* are

$$
PC(k) = V(k, \hat F^k) + k \, g(N, T), \qquad IC(k) = \ln V(k, \hat F^k) + k \, g(N, T),
$$

and the estimated number of factors $\hat k$ minimizes the chosen criterion over $0 \le k \le k_{\max}$. With $\hat\sigma^2$ a consistent estimate of $(NT)^{-1}\sum_{i=1}^{N}\sum_{t=1}^{T} E(e_{it}^2)$, the specific criteria are

$$
PC_{p1}(k) = V(k, \hat F^k) + k \hat\sigma^2 \frac{N + T}{NT} \ln\Bigl(\frac{NT}{N + T}\Bigr), \quad
PC_{p2}(k) = V(k, \hat F^k) + k \hat\sigma^2 \frac{N + T}{NT} \ln C_{NT}^2, \quad
PC_{p3}(k) = V(k, \hat F^k) + k \hat\sigma^2 \frac{\ln C_{NT}^2}{C_{NT}^2},
$$

and $IC_{p1}, IC_{p2}, IC_{p3}$, which replace $V(k, \hat F^k)$ by $\ln V(k, \hat F^k)$ and drop the factor $\hat\sigma^2$.

Unlike the classical information criteria, the penalty depends on both $N$ and $T$. The source prints the quantity that $\hat\sigma^2$ estimates as $(NT)^{-1}\sum_{i,t} E(e_{it})^2$; since $E(e_{it}) = 0$ by the model's assumptions, that quantity would be $0$, and the page states the intended average error variance $E(e_{it}^2)$.

## Depends on

- [Approximate factor model](approximate-factor-model.md)
- [Principal-components estimator of the factors](principal-components-factor-estimator.md)

## Proof depends on

None: this page defines objects and states no result that needs a proof.

## Sources

- J. Bai and S. Ng, "Determining the number of factors in approximate factor models", *Econometrica* 70(1):191–221, 2002, <https://doi.org/10.1111/1468-0262.00273>: Section 4 with equation (7) (the criterion $PC$ and $k_{\max}$) and Corollary 1 (the criterion $IC$), Section 5 with equation (9).
