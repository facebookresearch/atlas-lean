# Unbiased gradient estimation for energy-based latent variable models

Replacing finite-step contrastive divergence by a coupled unbiased Gibbs estimator yields an exactly unbiased stochastic log-likelihood gradient $\tilde{g}(\theta)$ for energy-based latent variable models with uniformly bounded second moment and finite expected meeting time.

Consider an energy-based latent variable model $p(v, h; \theta) = \exp(-E(v, h; \theta)) / Z(\theta)$ on visible and hidden variables $(v, h) \in \mathcal{V} \times \mathcal{H}$ with compact parameter space $\Theta \subset \mathbb{R}^d$, where $E(v, h; \theta)$ is continuously differentiable in $\theta$, $f(v, h; \theta) := \nabla_\theta E(v, h; \theta)$, and the marginal log-likelihood $\ell(\theta; v) = \log \int p(v, h; \theta)\,dh$ satisfies the score identity $\nabla_\theta \ell(\theta; v) = -\mathbb{E}_{h \sim p(h \mid v; \theta)}[f(v, h; \theta)] + \mathbb{E}_{(v', h') \sim p(\cdot, \cdot; \theta)}[f(v', h'; \theta)]$ (justified under dominated differentiation: for each $\theta_0 \in \Theta$, there exist a neighborhood $U$ of $\theta_0$ and an integrable $g$ dominating $|\nabla_\theta \exp(-E(v', h'; \theta))|$ for $\theta \in U$).

Let $(\xi_t, \eta_t)_{t \ge 0}$ be a lag-$1$ faithful coupled bipartite Gibbs chain (Algorithm 1 of Qiu, Zhang, and Wang 2020) initialized at $\xi_0 = \eta_0 = (v, h)$ with meeting time $\tau = \inf\{t \ge 1 : \xi_t = \eta_{t-1}\}$, and define the **Unbiased Contrastive Divergence (UCD)** gradient estimator (Algorithm 2) for fixed $k \ge 0$ by

$$
\tilde{g}(\theta) := -\mathbb{E}_{h \sim p(h \mid v; \theta)}\bigl[f(v, h; \theta)\bigr] + f(\xi_k; \theta) + \sum_{t = k + 1}^{\tau - 1} \bigl(f(\xi_t; \theta) - f(\eta_{t - 1}; \theta)\bigr).
$$

Suppose the Gibbs sampler is $\varphi$-irreducible and aperiodic and satisfies Qiu, Zhang, and Wang Assumptions 1 and 2 (uniform bipartite drift functions $r : \mathcal{V} \to [1, \infty)$ and $l : \mathcal{H} \to [1, \infty)$ with $\gamma_1 \gamma_2 < 1$, small sublevel minorization, and $(2+\eta)$-moment bounds on $f$). Then there exist constants $D_1, D_2 > 0$ such that for every $\theta \in \Theta$:

$$
\mathbb{E}\bigl[\tilde{g}(\theta)\bigr] = \nabla_\theta \ell(\theta; v), \qquad \mathbb{E}\bigl[\|\tilde{g}(\theta)\|_2^2\bigr] \le D_1, \qquad \mathbb{E}[\tau] \le D_2.
$$

## Depends on

- [Exact telescoping and zero burn-in bias of coupled unbiased MCMC](../glynn-rhee-and-coupled-telescoping/exact-telescoping-and-zero-burn-in-bias.md)
- [Drift and minorization imply geometric meeting times](drift-and-minorization-implies-geometric-meeting-times.md)

## Proof depends on

- [Exact telescoping and zero burn-in bias of coupled unbiased MCMC](../glynn-rhee-and-coupled-telescoping/exact-telescoping-and-zero-burn-in-bias.md)
- [Drift and minorization imply geometric meeting times](drift-and-minorization-implies-geometric-meeting-times.md)

## Sources

- Y. Qiu, L. Zhang, and X. Wang, *Unbiased Contrastive Divergence Algorithm for Training Energy-Based Latent Variable Models*, in International Conference on Learning Representations (ICLR 2020), §3 and Theorem 1, [OpenReview](https://openreview.net/forum?id=r1eyceSYPr), [arXiv:1906.04684](https://arxiv.org/abs/1906.04684).
- P. E. Jacob, J. O'Leary, and Y. F. Atchadé, *Unbiased Markov chain Monte Carlo methods with couplings*, Journal of the Royal Statistical Society Series B 82(3) (2020), 543–600, §3 (Proposition 1), [DOI:10.1111/rssb.12336](https://doi.org/10.1111/rssb.12336).
