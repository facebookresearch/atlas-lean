# Central limit theorem for geometrically ergodic reversible Markov chains

This node is still to be broken down. It covers the central limit theorem behind error estimates for Markov chain Monte Carlo averages.

Let $(X_n)_{n \ge 0}$ be a Markov chain on a general state space $\mathcal{X}$ with transition kernel $P$ and stationary distribution $\pi$, and write $\|\mu - \nu\| = \sup_A |\mu(A) - \nu(A)|$ for the [total variation distance](../convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md) between probability measures.

- The chain is *geometrically ergodic* if there are $0 < \rho < 1$ and $M : \mathcal{X} \to [0, \infty)$, finite $\pi$-almost everywhere, with $\|P^n(x, \cdot) - \pi\| \le M(x)\rho^n$ for all $n \ge 1$ and $\pi$-almost every $x$. It is *uniformly ergodic* if there are $0 < \rho < 1$ and a constant $M < \infty$ with $\|P^n(x, \cdot) - \pi\| \le M\rho^n$ for all $n \ge 1$ and every $x \in \mathcal{X}$.
- A function $h : \mathcal{X} \to \mathbb{R}$ with $\pi(|h|) < \infty$ satisfies a *$\sqrt n$-central limit theorem* if there is $\sigma^2 < \infty$ such that $n^{-1/2} \sum_{i=1}^n \bigl(h(X_i) - \pi(h)\bigr)$ [converges in distribution](../convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/weak-convergence-bounded-continuous.md) to $N(0, \sigma^2)$ (the degenerate case $\sigma^2 = 0$ meaning convergence to $0$). Under the theorem's hypotheses below, for the stationary chain, $\sigma^2 = \lim_{n\to\infty} \frac1n \mathbb{E}\bigl[(\sum_{i=1}^n (h(X_i) - \pi(h)))^2\bigr]$.

**Theorem.** Let the chain be $\varphi$-irreducible and aperiodic, geometrically ergodic, and reversible with respect to $\pi$, and let $\pi(h^2) < \infty$. Then $h$ satisfies a $\sqrt n$-central limit theorem, both for the stationary chain ($X_0 \sim \pi$) and for the chain started at $X_0 = x$, for $\pi$-almost every $x$.

For Metropolis–Hastings and random-scan Gibbs samplers satisfying the theorem's assumptions, $\hat\sigma/\sqrt n$ is an estimated Monte Carlo standard error when $\hat\sigma$ consistently estimates the long-run standard deviation $\sigma$. When $\operatorname{Var}_\pi(h) > 0$, $\sigma^2 = \tau \operatorname{Var}_\pi(h)$ with the integrated autocorrelation time $\tau = \sum_{k \in \mathbb{Z}} \operatorname{Corr}(h(X_0), h(X_k))$, for the stationary chain. When $\operatorname{Var}_\pi(h) = 0$, $\sigma^2 = 0$. Deterministic-scan Gibbs samplers are usually not reversible and need the $2 + \delta$ moment condition below or another argument. Without reversibility, geometric ergodicity and $\pi(h^2) < \infty$ do not suffice (Häggström's counterexample), though $\pi(|h|^{2+\delta}) < \infty$ for some $\delta > 0$ does; uniformly ergodic chains need only $\pi(h^2) < \infty$. For finite irreducible chains see the [central limit theorem for finite Markov chains](../central-limit-theorems/central-limit-theorem-for-finite-markov-chains.md).

## Expansion

A good expansion has pages for: $\varphi$-irreducibility and aperiodicity on a general state space, as the source's §3.2 uses them; geometric and uniform ergodicity as definitions; the drift and minorization criterion for geometric ergodicity (the source's Theorem 9, beside the existing [Foster–Lyapunov criteria](../markov-chains/foster-lyapunov-criteria/README.md)); the equivalence, for reversible chains, of geometric ergodicity with a spectral gap of $P$ on $L^2_0(\pi)$, by Roberts and Rosenthal, Geometric ergodicity and hybrid Markov chains, *Electronic Communications in Probability* 2 (1997), 13–25; the Kipnis–Varadhan central limit theorem for reversible chains with $\sigma^2 < \infty$ (the source's Theorem 27); the theorem above as a corollary of the last two; and the extension from stationary to $\pi$-almost every starting point by coupling (the source's Proposition 29). The spectral-gap and Kipnis–Varadhan steps need their own papers opened for locators.

## Depends on

- [Total variation distance between finite measures](../convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)
- [Convergence in distribution through bounded continuous functions](../convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/weak-convergence-bounded-continuous.md)
- [Detailed balance makes the joint law symmetric](../bayesian-statistics/function-space-mcmc/map-swap-comp-prod-eq-of-is-reversible.md), for reversibility of a kernel with respect to $\pi$.

## Proof depends on

- [Total variation distance between finite measures](../convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)

## Sources

- G. O. Roberts and J. S. Rosenthal, General state space Markov chains and MCMC algorithms, *Probability Surveys* 1 (2004), 20–71, doi:10.1214/154957804100000024, journal-formatted author copy <https://arxiv.org/abs/math/0404033v4>: §3.1 (total variation distance), §3.3 (definition of uniform ergodicity, with the bound for every starting state, and Proposition 7), §3.4 (definition of geometric ergodicity, Theorem 9), §2 (the random-scan Gibbs sampler is reversible, the deterministic-scan one usually not); §5 (Central limit theorems for Markov chains): the definition of a $\sqrt n$-CLT and the formula (19) for $\sigma^2$, Theorems 23 and 24, Theorem 25 (geometrically ergodic and reversible chains, $\pi(h^2) < \infty$; attributed to Corollary 3 of Roberts and Rosenthal, 1997), Theorem 26 (Häggström's counterexample), Theorem 27 (Kipnis–Varadhan) and Proposition 29 (starting from $\pi$-almost every $x$).
