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

- [Excursion estimate above a regular profile for a 1D scale-invariant Gaussian field](log-correlated-gaussian-excursion-above-profile.md)
- [Existence of 1D critical Gaussian multiplicative chaos and Seneta–Heyde equivalence](critical-gmc-existence-and-seneta-heyde-equivalence.md)

## Expansion

Write $t=\log(1/\varepsilon)$ and $Y_t=h_{e^{-t}}-\sqrt{2}\,t$. In Madaule's notation the threshold for $\sup_D Y_t$ is $a_t-z$, where $a_t=-3\log t/(2\sqrt{2})$. Taking $z=-x$ gives the threshold in the displayed distribution function.

Condition on the field at an intermediate scale. After rescaling, compact support of $k$ makes the later increments in blocks separated by unit gaps independent, conditional on the earlier field. The conditioned field supplies the regular profile in the excursion estimate. Multiply the conditional probabilities of no excursion in those blocks and control the probability of an excursion in the gaps separately. In the exponent, the term involving the critical additive mass vanishes and the derivative-martingale term converges to $\mu'(D)$. The argument uses this convergence, not a Seneta–Heyde rescaling of the additive mass.

The [branching random walk extremum](bramson-aidekon-maximum-of-branching-random-walk.md) is an analogy for the limit law; its theorem is not an input to the Gaussian-field proof.

## Sources

- T. Madaule, *Maximum of a log-correlated Gaussian field*, Ann. Inst. Henri Poincaré Probab. Stat. 51 (2015), no. 4, 1369–1431, [DOI](https://doi.org/10.1214/14-AIHP633), Theorem 1.1 and Eq. (1.9) (limiting law), and Section 3 (derivation from the profile estimate). [Manuscript, arXiv:1307.1365v3](https://arxiv.org/abs/1307.1365v3).
