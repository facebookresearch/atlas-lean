# Central limit theorem for the score of the conditional log-likelihood

In an [autoregressive model with Markov regime](autoregressive-models-with-markov-regime.md) satisfying (A1), (A2) and (A6)–(A8) on a neighbourhood of the true parameter $\theta^*$, let the observations be the stationary process of the model at $\theta^*$, and let $\ell_n(\theta, x_0)$ be the [conditional log-likelihood](conditional-log-likelihood-with-markov-regime.md). The score increments given the infinite past, $\Delta_{k,\infty}(\theta^*)$, the conditional expectations of the complete-data score at time $k$ given the observations up to time $k$ in the limit of an infinite past, form a stationary, ergodic, square-integrable martingale increment sequence. Let

$$I(\theta^*) = E_{\theta^*}\bigl[\Delta_{0,\infty}(\theta^*)\,\Delta_{0,\infty}(\theta^*)^{\mathsf T}\bigr],$$

the asymptotic Fisher information. Then for every $x_0 \in \mathsf X$,

$$n^{-1/2}\,\nabla_\theta\,\ell_n(\theta^*, x_0) \to N\bigl(0, I(\theta^*)\bigr) \qquad \text{in distribution under } P_{\theta^*}$$

(Douc, Moulines and Rydén 2004, Theorem 2).

## Depends on

- [Autoregressive models with Markov regime](autoregressive-models-with-markov-regime.md)
- [The conditional log-likelihood of an autoregression with Markov regime](conditional-log-likelihood-with-markov-regime.md)

## Proof depends on

- [Deterministic geometric forgetting of the conditional regime](forgetting-of-the-conditional-regime.md): it controls the difference between the score increments given finite and infinite pasts; with the central limit theorem for stationary ergodic square-integrable martingale increments, it gives the limit

## Sources

- R. Douc, É. Moulines and T. Rydén, Asymptotic properties of the maximum likelihood estimator in autoregressive models with Markov regime, Ann. Statist. 32 (2004), 2254–2304; arXiv:math/0503681, Section 6.1, the Fisher identity, the definition of $\Delta_{k,\infty}$ and of $I(\theta^*)$, and Theorem 2. <https://arxiv.org/abs/math/0503681>
