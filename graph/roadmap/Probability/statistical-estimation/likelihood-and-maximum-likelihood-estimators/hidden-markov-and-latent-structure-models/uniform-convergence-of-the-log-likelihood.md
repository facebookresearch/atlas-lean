# Uniform convergence of the normalized conditional log-likelihood

In an [autoregressive model with Markov regime](autoregressive-models-with-markov-regime.md) satisfying (A1)–(A4), let the observations be the stationary process of the model at the true parameter $\theta^* \in \Theta$, and let $\ell_n(\theta, x_0)$ be the [conditional log-likelihood](conditional-log-likelihood-with-markov-regime.md). Let

$$\ell(\theta) = E_{\theta^*}\Bigl[\lim_{m \to \infty} \log \bar p_\theta(Y_1 \mid Y_{-m}, \dots, Y_0)\Bigr],$$

the expected log conditional density of one observation under $\theta$ given the infinite past; the limit exists almost surely and in $L^1$. Then $\ell$ is continuous on $\Theta$, and

$$\lim_{n \to \infty}\ \sup_{\theta \in \Theta}\ \sup_{x_0 \in \mathsf X}\ \bigl|n^{-1}\ell_n(\theta, x_0) - \ell(\theta)\bigr| = 0 \qquad P_{\theta^*}\text{-almost surely}$$

(Douc, Moulines and Rydén 2004, Propositions 1 and 2 and Lemma 4). Under (A1)–(A3) alone, $n^{-1}\ell_n(\theta, x_0) \to \ell(\theta)$ for each $\theta$ and $x_0$, almost surely and in $L^1$ (Proposition 1).

## Depends on

- [Autoregressive models with Markov regime](autoregressive-models-with-markov-regime.md)
- [The conditional log-likelihood of an autoregression with Markov regime](conditional-log-likelihood-with-markov-regime.md)

## Proof depends on

- [Deterministic geometric forgetting of the conditional regime](forgetting-of-the-conditional-regime.md): it makes the log conditional densities given finite and infinite pasts uniformly close, so that the normalized log-likelihood is approximated by the sample mean of a stationary ergodic sequence

## Sources

- R. Douc, É. Moulines and T. Rydén, Asymptotic properties of the maximum likelihood estimator in autoregressive models with Markov regime, Ann. Statist. 32 (2004), 2254–2304; arXiv:math/0503681, Section 4, Corollary 2, Propositions 1 and 2, Lemma 4, and the formula for $\ell$ in the proof of Proposition 3. <https://arxiv.org/abs/math/0503681>
