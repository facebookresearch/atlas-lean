# Finite moments and variance bounds for coupled unbiased MCMC

If the meeting time $\tau$ satisfies a polynomial tail bound $\mathbb{P}(\tau > t) \le C t^{-\beta}$ and the observable has uniformly bounded $L^q$ moments along the chain, then $H_k(X, Y)$ has finite $p$-th moment whenever $1/q + 1/\beta < 1/p$.

Let $(X_t, Y_{t-1})$ be a lag-$1$ faithful coupling of a Markov kernel $P$ with meeting time $\tau$, let $h : \mathcal{X} \to \mathbb{R}$ be measurable, and fix $p \in [1, \infty)$. Assume there exist $q > p$ and $\beta > 0$ such that

$$
\frac{1}{q} + \frac{1}{\beta} < \frac{1}{p},
$$

together with a uniform $L^q$-moment bound $M_q := \sup_{t \ge 0} \|h(X_t)\|_{L^q} < \infty$ and a polynomial meeting-time tail $\mathbb{P}(\tau > t) \le C \, t^{-\beta}$ for all $t \ge 1$ and some $C < \infty$. Then for every $k \ge 0$,

$$
\|H_k(X, Y)\|_{L^p} \le M_q + 2 M_q \, C^{1/p - 1/q} \sum_{t=k+1}^\infty t^{-\beta(1/p - 1/q)} < \infty.
$$

In particular, for finite variance ($p = 2$), whenever $M_q < \infty$ for some $q > 2$ and $\beta > 2q / (q - 2)$ (or $\beta > 2$ for bounded $h$, where $q = \infty$), $H_k(X, Y)$ has finite variance and satisfies $\mathbb{E}[H_k(X, Y)] = \pi(h)$ provided $\mathbb{E}[h(X_m)] \to \pi(h)$.

## Proof sketch

Apply Minkowski's inequality in $L^p$ to $H_k(X, Y) = h(X_k) + \sum_{t=k+1}^\infty (h(X_t) - h(Y_{t-1})) \mathbf{1}_{\tau > t}$. For each term $t \ge k+1$, apply Hölder's inequality with conjugate exponents $r = q/p > 1$ and $r' = q/(q - p)$: $\|(h(X_t) - h(Y_{t-1})) \mathbf{1}_{\tau > t}\|_{L^p} \le \|h(X_t) - h(Y_{t-1})\|_{L^q} \, \mathbb{P}(\tau > t)^{1/p - 1/q} \le 2 M_q C^{1/p - 1/q} t^{-\beta(1/p - 1/q)}$. Because $\beta(1/p - 1/q) > 1$, the series converges.

## Depends on

- [Jacob–O'Leary–Atchadé unbiased MCMC estimator](../glynn-rhee-and-coupled-telescoping/jacob-oleary-atchade-unbiased-mcmc-estimator.md)
- [Exact telescoping and zero burn-in bias of coupled unbiased MCMC](../glynn-rhee-and-coupled-telescoping/exact-telescoping-and-zero-burn-in-bias.md)

## Proof depends on

- [Jacob–O'Leary–Atchadé unbiased MCMC estimator](../glynn-rhee-and-coupled-telescoping/jacob-oleary-atchade-unbiased-mcmc-estimator.md)
- [Exact telescoping and zero burn-in bias of coupled unbiased MCMC](../glynn-rhee-and-coupled-telescoping/exact-telescoping-and-zero-burn-in-bias.md)

## Sources

- L. Middleton, G. Deligiannidis, A. Doucet, and P. E. Jacob, *Unbiased Markov chain Monte Carlo for intractable target distributions*, Electronic Journal of Statistics 14(2) (2020), 2842–2891, Theorem 1 and Proposition 1, [DOI:10.1214/20-EJS1727](https://doi.org/10.1214/20-EJS1727).
- P. E. Jacob, J. O'Leary, and Y. F. Atchadé, *Unbiased Markov chain Monte Carlo methods with couplings*, Journal of the Royal Statistical Society Series B 82(3) (2020), 543–600, §3.1 (Proposition 1), [DOI:10.1111/rssb.12336](https://doi.org/10.1111/rssb.12336).
