# Deterministic geometric forgetting of the conditional regime

In an [autoregressive model with Markov regime](autoregressive-models-with-markov-regime.md) satisfying (A1), let $\sigma_- = \inf_\theta \inf_{x, x'} q_\theta(x, x') > 0$, $\sigma_+ = \sup_\theta \sup_{x, x'} q_\theta(x, x') < \infty$ and $\rho = 1 - \sigma_-/\sigma_+$. Fix integers $m \le n$ and $\theta \in \Theta$, and work under the stationary law $P_\theta$.

Given the observations $Y_m, \dots, Y_n$, the regime $(X_k)_{k \ge m}$ is an inhomogeneous Markov chain. For each $k > m$, its transition from $X_{k-1}$ is minorized by $\sigma_-/\sigma_+$ times a probability measure on $\mathsf X$ that depends on the observations but not on $X_{k-1}$. Consequently, for every $k \ge m$, all probability measures $\mu_1, \mu_2$ on $\mathsf X$ and all observations,

$$\Bigl\lVert \int P_\theta(X_k \in \cdot \mid X_m = x, Y_m^n)\,\mu_1(dx) - \int P_\theta(X_k \in \cdot \mid X_m = x, Y_m^n)\,\mu_2(dx) \Bigr\rVert_{TV} \le \rho^{\,k-m}.$$

The bound depends neither on the observations nor on $\theta$ (Douc, Moulines and Rydén 2004, Lemma 1 and Corollary 1).

## Depends on

- [Autoregressive models with Markov regime](autoregressive-models-with-markov-regime.md)
- [Total variation distance](../../../markov-chains/mixing-times-of-markov-chains/tv-dist.md)

## Remarks

A related bound for a homogeneous chain on a finite state space is [Doeblin's argument](../../../markov-chains/convergence-theorem-for-finite-markov-chains/tv-dist-pow-le-of-minorization.md).

## Sources

- R. Douc, É. Moulines and T. Rydén, Asymptotic properties of the maximum likelihood estimator in autoregressive models with Markov regime, Ann. Statist. 32 (2004), 2254–2304; arXiv:math/0503681, Section 3, Lemma 1 and Corollary 1. <https://arxiv.org/abs/math/0503681>
