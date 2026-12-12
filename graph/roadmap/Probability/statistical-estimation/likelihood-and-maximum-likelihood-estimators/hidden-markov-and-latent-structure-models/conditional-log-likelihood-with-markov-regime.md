# The conditional log-likelihood of an autoregression with Markov regime

In an [autoregressive model with Markov regime](autoregressive-models-with-markov-regime.md) of order $s$, take observations $Y_{-s+1}, \dots, Y_n$ and an initial regime $x_0 \in \mathsf X$. The log-likelihood conditional on the initial observations $\bar Y_0 = (Y_0, \dots, Y_{-s+1})$ and on $X_0 = x_0$ is

$$\ell_n(\theta, x_0) = \log \int \cdots \int \prod_{k=1}^n q_\theta(x_{k-1}, x_k)\, g_\theta(Y_k \mid \bar Y_{k-1}, x_k)\; \mu(dx_1) \cdots \mu(dx_n),$$

where $\bar Y_{k-1} = (Y_{k-1}, \dots, Y_{k-s})$. A conditional maximum likelihood estimator is any $\hat\theta_{n, x_0} \in \Theta$ maximizing $\theta \mapsto \ell_n(\theta, x_0)$. When $\mathsf X = \{1, \dots, d\}$ is finite, the integral is the matrix product $\mathbf 1_{x_0}^{\mathsf T} \prod_{k=1}^n Q_\theta G_\theta(Y_k \mid \bar Y_{k-1})\,\mathbf 1$, with $Q_\theta$ the transition matrix and $G_\theta(y \mid \bar y) = \operatorname{diag}(g_\theta(y \mid \bar y, i))_i$ (Douc, Moulines and Rydén 2004, Section 1, equations (1) and (2), and Section 4, equation (6)).

## Depends on

- [Autoregressive models with Markov regime](autoregressive-models-with-markov-regime.md)

## Sources

- R. Douc, É. Moulines and T. Rydén, Asymptotic properties of the maximum likelihood estimator in autoregressive models with Markov regime, Ann. Statist. 32 (2004), 2254–2304; arXiv:math/0503681, Section 1, equations (1) and (2), and Section 4, equations (5) and (6). <https://arxiv.org/abs/math/0503681>
