# Stein's two-stage fixed-width confidence interval

With an unknown normal variance no fixed sample size guarantees a confidence interval of prescribed width, but Stein's two-stage rule, which sets the total sample size from a pilot variance estimate, guarantees coverage at least $1 - \alpha$ at every parameter value.

**Theorem (Stein).** Let $X_1, X_2, \dots$ be i.i.d. $N(\mu, \sigma^2)$ with $(\mu, \sigma^2) \in \mathbb{R} \times (0, \infty)$ unknown, fix a half-width $d > 0$, a level $0 < \alpha < 1$ and a pilot size $m \ge 2$. Let $s_m^2$ be the sample variance of $X_1, \dots, X_m$, let $t = t_{m-1, 1-\alpha/2}$ be the upper $\alpha/2$ quantile of Student's $t$ distribution with $m-1$ degrees of freedom, and set

$$
N = \max\Bigl\{ m,\ \Bigl\lfloor \frac{t^2 s_m^2}{d^2} \Bigr\rfloor + 1 \Bigr\}.
$$

Then $\sqrt{N}(\bar X_N - \mu)/s_m$ has exactly the $t$ distribution with $m - 1$ degrees of freedom, and consequently

$$
\mathbb{P}_{\mu,\sigma^2}\bigl( |\bar X_N - \mu| \le d \bigr) \ \ge\ 1 - \alpha \quad \text{for all } (\mu, \sigma^2).
$$

## Expansion

The node needs: independence of the sample mean and sample variance of the pilot sample; the fact that $N$ is a function of $s_m^2$ only, so conditionally on $s_m^2$ the sample mean $\bar X_N$ of the first $N$ observations is $N(\mu, \sigma^2/N)$; hence $\sqrt N(\bar X_N - \mu)/\sigma$ is standard normal and independent of $s_m^2$, so dividing by $s_m/\sigma$ (with $(m-1)s_m^2/\sigma^2 \sim \chi^2_{m-1}$) gives the exact $t_{m-1}$ law. Coverage follows from $\sqrt N d/s_m \ge t$ by the definition of $N$.

## Depends on

- [Exact coverage of the one-sample t interval](../../../linear-models-multivariate/student-s-t-and-snedecor-s-f-distributions/normal-theory/one-sample-t-interval-coverage-eq.md)

## Proof depends on

- [Exact coverage of the one-sample t interval](../../../linear-models-multivariate/student-s-t-and-snedecor-s-f-distributions/normal-theory/one-sample-t-interval-coverage-eq.md)
- [O'Brien–Fleming alpha-spending function](../group-sequential-boundaries/obrien-fleming-alpha-spending-function.md)

## Sources

- C. Stein, "A two-sample test for a linear hypothesis whose power is independent of the variance", *The Annals of Mathematical Statistics*, 1945, Section 2, <https://doi.org/10.1214/aoms/1177731088>.
