# Convergence of the observed information of the conditional log-likelihood

In an [autoregressive model with Markov regime](autoregressive-models-with-markov-regime.md) satisfying (A1)–(A3) and (A6)–(A8) on a neighbourhood of the true parameter $\theta^*$, let the observations be the stationary process of the model at $\theta^*$, let $\ell_n(\theta, x_0)$ be the [conditional log-likelihood](conditional-log-likelihood-with-markov-regime.md) and $I(\theta^*)$ the asymptotic Fisher information of the [central limit theorem for the score](central-limit-theorem-for-the-score.md). Let $(\theta_n^*)$ be any, possibly random, sequence in $\Theta$ with $\theta_n^* \to \theta^*$ almost surely. Then for every $x_0 \in \mathsf X$,

$$-n^{-1}\,\nabla_\theta^2\,\ell_n(\theta_n^*, x_0) \to I(\theta^*) \qquad P_{\theta^*}\text{-almost surely}$$

(Douc, Moulines and Rydén 2004, Theorem 3).

## Depends on

- [Autoregressive models with Markov regime](autoregressive-models-with-markov-regime.md)
- [The conditional log-likelihood of an autoregression with Markov regime](conditional-log-likelihood-with-markov-regime.md)
- [Central limit theorem for the score of the conditional log-likelihood](central-limit-theorem-for-the-score.md): for the definition of $I(\theta^*)$

## Proof depends on

- [Deterministic geometric forgetting of the conditional regime](forgetting-of-the-conditional-regime.md): through the missing information principle, the observed information is approximated by the sample mean of a stationary ergodic sequence, uniformly near $\theta^*$

## Sources

- R. Douc, É. Moulines and T. Rydén, Asymptotic properties of the maximum likelihood estimator in autoregressive models with Markov regime, Ann. Statist. 32 (2004), 2254–2304; arXiv:math/0503681, Section 6.2, equation (22), Propositions 4 and 5, and Theorem 3. <https://arxiv.org/abs/math/0503681>
