# Communication-efficient surrogate likelihood (CSL) for multi-site M-estimation

In multi-site M-estimation across $k$ machines each holding $n$ i.i.d. observations ($N = k n$), minimizing the gradient-shifted surrogate loss $\widetilde{\mathcal{L}}(\theta) = \mathcal{L}_1(\theta) - \langle \theta, \nabla \mathcal{L}_1(\bar{\theta}) - \nabla \mathcal{L}_N(\bar{\theta}) \rangle$ requires $O(d)$ gradient communication per round and satisfies Theorem 3.1 and Corollary 3.2.

Let $k \ge 1$ machines each hold $n \ge 1$ i.i.d. observations ($N = k n$) from a regular low-dimensional parametric model with true parameter $\theta^* \in \operatorname{int}(\Theta)$ ($\Theta \subseteq \mathbb{R}^d$ compact and convex, Assumption PA), local empirical loss $\mathcal{L}_m(\theta) = \frac{1}{n} \sum_{i=1}^n \mathcal{L}(\theta; Z_{m,i})$, global empirical loss $\mathcal{L}_N(\theta) = \frac{1}{k} \sum_{m=1}^k \mathcal{L}_m(\theta)$, global minimizer $\hat{\theta} = \arg\min_{\theta \in \Theta} \mathcal{L}_N(\theta)$, and population risk $\mathcal{L}^*(\theta)$. Assume local convexity $\mu_- I_d \preceq I(\theta^*) = \nabla^2 \mathcal{L}^*(\theta^*) \preceq \mu_+ I_d$ (Assumption PB), global identifiability (Assumption PC), and 16th-moment gradient, Hessian, and Lipschitz-Hessian bounds on a neighborhood $U(\rho) = \{\theta : \|\theta - \theta^*\|_2 \le \rho\} \subset \Theta$ (Assumption PD).

Given an initial estimator $\bar{\theta} \in U(\rho)$, each machine transmits $\nabla \mathcal{L}_m(\bar{\theta})$ to machine 1, which forms the **surrogate loss function**

$$
\widetilde{\mathcal{L}}(\theta) = \mathcal{L}_1(\theta) - \bigl\langle \theta,\, \nabla \mathcal{L}_1(\bar{\theta}) - \nabla \mathcal{L}_N(\bar{\theta}) \bigr\rangle
$$

and computes any minimizer $\tilde{\theta} \in \arg\min_{\theta \in \Theta} \widetilde{\mathcal{L}}(\theta)$. Then (Jordan, Lee, and Yang 2019, Section 3.1):

1. **High-probability approximation to the global ERM (Theorem 3.1).** There exist constants $C_1, C_2 > 0$ independent of $(k, n, N)$ such that, with probability at least $1 - C_1 k n^{-8}$,

$$
\|\tilde{\theta} - \hat{\theta}\|_2 \le C_2\Bigl(\|\bar{\theta} - \hat{\theta}\|_2 + \|\hat{\theta} - \theta^*\|_2 + \|\nabla^2 \mathcal{L}_1(\theta^*) - \nabla^2 \mathcal{L}_N(\theta^*)\|_{\mathrm{op}}\Bigr)\|\bar{\theta} - \hat{\theta}\|_2.
$$

2. **Mean-squared error bound (Corollary 3.2).** Setting $A = \mathbb{E}[\|I(\theta^*)^{-1} \nabla \mathcal{L}(\theta^*; Z)\|_2^2]$, there exists a constant $C > 0$ independent of $(n, k, N)$ such that

$$
\mathbb{E}\bigl[\|\tilde{\theta} - \theta^*\|_2^2\bigr] \le \frac{A}{N} + \frac{C}{N\sqrt{N}} + \frac{C}{\sqrt{n N}} \min\!\left\{\frac{1}{\sqrt{n}},\; \bigl(\mathbb{E}[\|\bar{\theta} - \hat{\theta}\|_2^4]\bigr)^{1/4}\right\} + \frac{C}{n^4} \sqrt{\frac{k}{N}}.
$$

## Depends on

- [Heterogeneous non-i.i.d. multi-site federated estimation model](federated-non-iid-multi-site-model.md)
- [Density-ratio-tilted surrogate efficient score for multi-site data with site-specific nuisance parameters](../../../../Biology/epidemiology/sensitivity-specificity-and-predictive-values/causal-inference-and-biostatistics/distributed-multi-site-inference/density-ratio-tilted-surrogate-efficient-score.md)
- [Convergence and efficiency of the surrogate efficient score estimator](../../../../Biology/epidemiology/sensitivity-specificity-and-predictive-values/causal-inference-and-biostatistics/distributed-multi-site-inference/surrogate-efficient-score-convergence-and-efficiency.md)

## Proof depends on

- [Heterogeneous non-i.i.d. multi-site federated estimation model](federated-non-iid-multi-site-model.md)
- [Convergence and efficiency of the surrogate efficient score estimator](../../../../Biology/epidemiology/sensitivity-specificity-and-predictive-values/causal-inference-and-biostatistics/distributed-multi-site-inference/surrogate-efficient-score-convergence-and-efficiency.md)

## Sources

- M. I. Jordan, J. D. Lee, and Y. Yang, *Communication-efficient distributed statistical inference*, Journal of the American Statistical Association 114 (2019), 668–681, [DOI:10.1080/01621459.2018.1429274](https://doi.org/10.1080/01621459.2018.1429274) ([arXiv:1605.07689](https://arxiv.org/abs/1605.07689)), Section 2.2 (Eq. 8) and Section 3.1 (Assumptions PA–PD, Theorem 3.1, and Corollary 3.2).
