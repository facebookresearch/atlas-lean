# The limiting contrast is maximized exactly at the true parameter

In an [autoregressive model with Markov regime](autoregressive-models-with-markov-regime.md) satisfying (A1)–(A5), with true parameter $\theta^*$, let $\ell(\theta)$ be the limit of the normalized conditional log-likelihood from [uniform convergence of the normalized conditional log-likelihood](uniform-convergence-of-the-log-likelihood.md). Then $\ell(\theta) \le \ell(\theta^*)$ for every $\theta \in \Theta$, with equality if and only if $\theta = \theta^*$ (Douc, Moulines and Rydén 2004, Proposition 3).

## Depends on

- [Autoregressive models with Markov regime](autoregressive-models-with-markov-regime.md)
- [Uniform convergence of the normalized conditional log-likelihood](uniform-convergence-of-the-log-likelihood.md)

## Remarks

The source's claims beyond the statement above. Under (A1)–(A3), (A5) is equivalent to the condition that $\theta = \theta^*$ exactly when, for every $p \ge 1$, the expected log ratio of the conditional densities of $(Y_1, \dots, Y_p)$ under $\theta^*$ and $\theta$ given $\bar Y_0$ vanishes (Section 5, conditions (A5) and (A5′) and the lemmas that follow them).

## Sources

- R. Douc, É. Moulines and T. Rydén, Asymptotic properties of the maximum likelihood estimator in autoregressive models with Markov regime, Ann. Statist. 32 (2004), 2254–2304; arXiv:math/0503681, Section 5, (A5), Lemmas 5 and 6 and Proposition 3. <https://arxiv.org/abs/math/0503681>
