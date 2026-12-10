# Coupled Metropolis–Hastings kernels with maximally coupled proposals

Pairing two Metropolis–Hastings chains via a maximal (or reflection-maximal) coupling of their proposal kernels and a shared uniform acceptance variate defines a faithful coupled kernel $\bar{P}$ that preserves exact $\pi$-reversibility on both marginals.

Let $\pi$ be a target density on $(\mathcal{X}, \mathcal{B}, \lambda)$ and let $q(x, \cdot)$ be a proposal Markov kernel with Metropolis–Hastings acceptance probability $\alpha(x, y) = \min\!\left(1, \frac{\pi(y) q(y, x)}{\pi(x) q(x, y)}\right)$ (for $\pi(x) q(x, y) > 0$, and $0$ otherwise). Given current states $(x, y) \in \mathcal{X} \times \mathcal{X}$, one step of the **proposal-maximally coupled Metropolis–Hastings kernel** $\bar{P}((x, y), \cdot)$ proceeds as follows:

1. Sample coupled proposals $(X^*, Y^*)$ from a maximal coupling (or, for isotropic Gaussian proposals on $\mathbb{R}^d$, a reflection-maximal coupling) of $q(x, \cdot)$ and $q(y, \cdot)$.
2. Draw a single common uniform random variable $U \sim \mathrm{Unif}[0, 1]$ independent of $(X^*, Y^*)$.
3. Set $X' = X^*$ if $U \le \alpha(x, X^*)$ and $X' = x$ otherwise; simultaneously set $Y' = Y^*$ if $U \le \alpha(y, Y^*)$ and $Y' = y$ otherwise.

Then both marginals follow the exact Metropolis–Hastings transition kernel $P$, the coupling is faithful (when $x = y$, maximal coupling forces $X^* = Y^*$ a.s. and the shared $U$ forces $X' = Y'$ a.s.), and coalescence occurs whenever $X^* = Y^*$ and $U \le \min(\alpha(x, X^*), \alpha(y, Y^*))$.

## Depends on

- [Lagged faithful coupling of Markov chains](lagged-faithful-coupling-of-markov-chains.md)
- [Metropolis–Hastings with densities is reversible](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/markov-chain-monte-carlo/general-state-metropolis-hastings-reversibility.md)
- [Maximal couplings realize statistical distance](../../../foundations/statistical-distance-and-couplings/maximal-coupling-theorem.md)

## Proof depends on

- [Lagged faithful coupling of Markov chains](lagged-faithful-coupling-of-markov-chains.md)
- [Metropolis–Hastings with densities is reversible](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/markov-chain-monte-carlo/general-state-metropolis-hastings-reversibility.md)
- [Maximal couplings realize statistical distance](../../../foundations/statistical-distance-and-couplings/maximal-coupling-theorem.md)

## Sources

- P. E. Jacob, J. O'Leary, and Y. F. Atchadé, *Unbiased Markov chain Monte Carlo methods with couplings*, Journal of the Royal Statistical Society Series B 82(3) (2020), 543–600, §4.1, [DOI:10.1111/rssb.12336](https://doi.org/10.1111/rssb.12336).
- G. Wang, J. O'Leary, and P. E. Jacob, *Maximal couplings of the Metropolis–Hastings algorithm*, in Proceedings of the 24th International Conference on Artificial Intelligence and Statistics (AISTATS 2021), PMLR 130 (2021), 1225–1233, §2.2 (status-quo coupling), [PMLR](https://proceedings.mlr.press/v130/wang21c.html).
