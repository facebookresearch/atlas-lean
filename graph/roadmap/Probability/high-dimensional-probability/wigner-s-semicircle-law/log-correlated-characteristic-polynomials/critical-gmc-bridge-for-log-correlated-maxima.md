# Randomly shifted Gumbel limit of the maximum of a 1D ⋆-scale invariant field

For a one-dimensional $\star$-scale invariant log-correlated Gaussian field, the centered global maximum converges in law to a Gumbel law randomly shifted by the logarithm of the total mass $\mu'(D)$ of the critical Gaussian multiplicative chaos measure.

Let $D = [0, 1]$, let $(h_\varepsilon)_{\varepsilon \in (0, 1)}$ be a 1D $\star$-scale invariant unit-coefficient log-correlated Gaussian field on $D$ with covariance $\int_\varepsilon^1 \frac{k((x - y)/u)}{u}\, du$ ($k$ even, positive definite and $C^1$, with $k(0) = 1$ and $k(x) = 0$ for $|x| > 1$) and critical coupling $\gamma_c = \sqrt{2}$, and let $\mu'$ denote its nondegenerate 1D critical Gaussian multiplicative chaos (derivative martingale) measure on $D$.

1. **Convergence of the centered maximum via critical GMC:** As $\varepsilon \downarrow 0$, the centered supremum of $h_\varepsilon$ over $D$ converges in distribution to a randomly shifted Gumbel law whose random shift is $\frac{1}{\sqrt{2}} \log \mu'(D)$: there exists a deterministic constant $C_* > 0$ (depending on the cutoff kernel $k$) such that for every $x \in \mathbb{R}$,

    $$
    \lim_{\varepsilon \downarrow 0} \mathbb{P}\!\left(\sup_{x' \in D} h_\varepsilon(x') - \sqrt{2}\, \log\frac{1}{\varepsilon} + \frac{3}{2\sqrt{2}} \log\log\frac{1}{\varepsilon} \le x\right) = \mathbb{E}\!\left[\exp\Bigl(-C_*\, \mu'(D)\, e^{-\sqrt{2}\, x}\Bigr)\right].
    $$

## Depends on

- [Critical Gaussian multiplicative chaos and the derivative martingale](critical-gaussian-multiplicative-chaos-derivative-martingale.md)
- [Existence of 1D critical Gaussian multiplicative chaos and Seneta–Heyde equivalence](critical-gmc-existence-and-seneta-heyde-equivalence.md)

## Proof depends on

- [Existence of 1D critical Gaussian multiplicative chaos and Seneta–Heyde equivalence](critical-gmc-existence-and-seneta-heyde-equivalence.md)
- [Bramson–Aïdékon convergence of the branching random walk extremum](bramson-aidekon-maximum-of-branching-random-walk.md)

## Expansion

Break the proof down along the source's strategy (Madaule 2015, Section 1.2):

1. **Tail of the maximum above a profile:** the source's Proposition 1.2, which estimates the probability that the centered field exceeds a regular profile $\rho$ somewhere on $[0, R]$ by $C_*\int_{[0, R]}\rho(x)e^{-\sqrt{2}\rho(x)}\,dx$, up to a relative error that can be made arbitrarily small.
2. **From the tail to the law of the maximum:** as in the source's Section 3, apply the Markov property at an intermediate scale, rescale and split the domain into well-separated blocks on which the field is independent, apply step 1 on each block, and identify the limit through the convergence of the derivative martingale to $\mu'(D)$.

## Sources

- T. Madaule, *Maximum of a log-correlated Gaussian field*, Ann. Inst. Henri Poincaré Probab. Stat. 51 (2015), no. 4, 1369–1431, [DOI](https://doi.org/10.1214/14-AIHP633), Theorem 1.1.
