# Delta-method variance of a ratio as the variance of a first-order expansion

Let $\mu$ be
a probability measure, let $Y$ and $X$ be square-integrable real random variables, let $(y_0, x_0)$
be a point with $x_0 \ne 0$, and let $L$ be the derivative of $(y, x) \mapsto y / x$ at
$(y_0, x_0)$. Then:

1. the first-order expansion $y_0 / x_0 + L(Y - y_0, X - x_0)$ of $Y / X$ at $(y_0, x_0)$ has
   variance $\operatorname{Var} Y / x_0^2 + y_0^2 \operatorname{Var} X / x_0^4 -
   2 y_0 \operatorname{Cov}(Y, X) / x_0^3$;
2. if $Y$ and $X$ are independent, this variance is
   $\operatorname{Var} Y / x_0^2 + y_0^2 \operatorname{Var} X / x_0^4$.

## Sources

- S. Burgess, D. S. Small and S. G. Thompson, *Statistical Methods in Medical Research* 26 (2017), 2333–2355, §3.4.1, equation (4), which gives the square root of this expression, at the two estimates with their variances and covariance, as the asymptotic standard error of the ratio estimate, from the first terms of the delta method, and omits its last term for uncorrelated estimates. The statement as the variance of the first-order expansion is derived here.
