# Strong consistency of the conditional maximum likelihood estimator

In an [autoregressive model with Markov regime](autoregressive-models-with-markov-regime.md) satisfying (A1)–(A5), let the observations be the stationary process of the model at the true parameter $\theta^*$, and let $\hat\theta_{n, x_0}$ be a maximizer of the [conditional log-likelihood](conditional-log-likelihood-with-markov-regime.md) $\theta \mapsto \ell_n(\theta, x_0)$. Then for every $x_0 \in \mathsf X$,

$$\hat\theta_{n, x_0} \to \theta^* \qquad P_{\theta^*}\text{-almost surely}$$

(Douc, Moulines and Rydén 2004, Theorem 1).

## Depends on

- [Autoregressive models with Markov regime](autoregressive-models-with-markov-regime.md)
- [The conditional log-likelihood of an autoregression with Markov regime](conditional-log-likelihood-with-markov-regime.md)

## Proof depends on

- [Uniform convergence of the normalized conditional log-likelihood](uniform-convergence-of-the-log-likelihood.md)
- [The limiting contrast is maximized exactly at the true parameter](limiting-contrast-maximized-at-true-parameter.md): with the uniform convergence and the compactness of $\Theta$, every limit point of $\hat\theta_{n, x_0}$ maximizes $\ell$

## Remarks

A Lean statement of the special case of finitely many hidden states and observation values, with positive transition and emission probabilities, is [strong consistency under identifiability](../../../../Biology/not-yet-classified/hidden-markov-mleconsistency/tendsto-mle-of-identifiable.md).

## Sources

- R. Douc, É. Moulines and T. Rydén, Asymptotic properties of the maximum likelihood estimator in autoregressive models with Markov regime, Ann. Statist. 32 (2004), 2254–2304; arXiv:math/0503681, Section 5, Theorem 1. <https://arxiv.org/abs/math/0503681>
