# Asymptotic normality of the conditional maximum likelihood estimator

In an [autoregressive model with Markov regime](autoregressive-models-with-markov-regime.md) satisfying (A1)–(A8), with the true parameter $\theta^*$ in the interior of $\Theta$, let the observations be the stationary process of the model at $\theta^*$ and let $\hat\theta_{n, x_0}$ be a maximizer of the [conditional log-likelihood](conditional-log-likelihood-with-markov-regime.md) $\theta \mapsto \ell_n(\theta, x_0)$. If the asymptotic Fisher information $I(\theta^*)$ of the [central limit theorem for the score](central-limit-theorem-for-the-score.md) is positive definite, then for every $x_0 \in \mathsf X$,

$$\sqrt n\,\bigl(\hat\theta_{n, x_0} - \theta^*\bigr) \to N\bigl(0, I(\theta^*)^{-1}\bigr) \qquad \text{in distribution under } P_{\theta^*}$$

(Douc, Moulines and Rydén 2004, Theorem 4).

## Depends on

- [Autoregressive models with Markov regime](autoregressive-models-with-markov-regime.md)
- [The conditional log-likelihood of an autoregression with Markov regime](conditional-log-likelihood-with-markov-regime.md)
- [Central limit theorem for the score of the conditional log-likelihood](central-limit-theorem-for-the-score.md): for the definition of $I(\theta^*)$

## Proof depends on

- [Strong consistency of the conditional maximum likelihood estimator](strong-consistency-of-the-conditional-mle.md)
- [Central limit theorem for the score of the conditional log-likelihood](central-limit-theorem-for-the-score.md)
- [Convergence of the observed information of the conditional log-likelihood](convergence-of-the-observed-information.md): applied along a sequence between $\hat\theta_{n, x_0}$ and $\theta^*$ in a Taylor expansion of the score

## Remarks

The source's claims beyond the statement above (Douc, Moulines and Rydén 2004, Sections 1 and 7), carried unchanged from the page this one replaces: Section 7 extends both results to nonstationary observations. They record that Baum and Petrie (1966) had proved consistency and asymptotic normality of the maximum likelihood estimator for hidden Markov models in which both the observed and the hidden variables take finitely many values.

## Sources

- R. Douc, É. Moulines and T. Rydén, Asymptotic properties of the maximum likelihood estimator in autoregressive models with Markov regime, Ann. Statist. 32 (2004), 2254–2304; arXiv:math/0503681, Section 6, Theorem 4, with Section 1 and Section 7 for the remarks. <https://arxiv.org/abs/math/0503681>
- Original result: L. E. Baum and T. Petrie, Statistical inference for probabilistic functions of finite state Markov chains, Ann. Math. Statist. 37 (1966), 1554–1563. <https://doi.org/10.1214/aoms/1177699147> The finite-state statement follows Douc, Moulines and Rydén, Section 1.
