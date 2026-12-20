# Quadratic mean differentiability implies local asymptotic normality

If a dominated parametric model $\{P_\theta : \theta \in \Theta \subseteq \mathbb{R}^d\}$ is differentiable in quadratic mean at $\theta_0 \in \operatorname{int}(\Theta)$ with score $\dot{\ell}_{\theta_0}$ and Fisher information $I_{\theta_0}$, then the i.i.d. product experiments at $\theta_0 + h/\sqrt{n}$ satisfy the local asymptotic normality (LAN) expansion for every $h \in \mathbb{R}^d$.

Let $d \ge 1$, let $\Theta \subseteq \mathbb{R}^d$, and assume that the dominated experiment $\{P_\theta : \theta \in \Theta\}$ is differentiable in quadratic mean at $\theta_0 \in \operatorname{int}(\Theta)$ with score $\dot{\ell}_{\theta_0} \in L^2(P_{\theta_0}; \mathbb{R}^d)$ and Fisher information matrix $I_{\theta_0} = \mathbb{E}_{P_{\theta_0}}[\dot{\ell}_{\theta_0}\dot{\ell}_{\theta_0}^\top]$. For any sequence $h_n \to h$ in $\mathbb{R}^d$ (with $n$ large enough that $\theta_0 + h_n/\sqrt{n} \in \Theta$), let $X_1, \dots, X_n$ denote the i.i.d. coordinate projections under $P_{\theta_0}^{\otimes n}$ and set $\Delta_n = \frac{1}{\sqrt{n}}\sum_{i=1}^n \dot{\ell}_{\theta_0}(X_i)$. Then under $P_{\theta_0}^{\otimes n}$:

1. $\Delta_n \xrightarrow{d} N_d(0, I_{\theta_0})$ as $n \to \infty$;
2. the log-likelihood ratio of $P_{\theta_0 + h_n/\sqrt{n}}^{\otimes n}$ relative to $P_{\theta_0}^{\otimes n}$ satisfies

$$
\log \frac{dP_{\theta_0 + h_n/\sqrt{n}}^{\otimes n}}{dP_{\theta_0}^{\otimes n}}(X_1, \dots, X_n) = h^\top \Delta_n - \frac{1}{2} h^\top I_{\theta_0} h + o_{P_{\theta_0}^{\otimes n}}(1) \qquad \text{as } n \to \infty.
$$

In particular, setting $h_n \equiv h$ gives the LAN expansion at every local direction $h \in \mathbb{R}^d$ without assuming pointwise derivatives or Cramér third-derivative envelopes.

## Proof sketch

Set $P_{n,i} = P_{\theta_0}$, $Q_{n,i} = P_{\theta_0 + h_n/\sqrt{n}}$, and $W_{n,i} = 2\bigl(\sqrt{p_{\theta_0 + h_n/\sqrt{n}}(X_i)/p_{\theta_0}(X_i)} - 1\bigr)$ on $\{p_{\theta_0}(X_i) > 0\}$. By QMD at $\theta_0$, the $L^2(\mu)$-remainder $r_n(x) = \sqrt{p_{\theta_0 + h_n/\sqrt{n}}(x)} - \sqrt{p_{\theta_0}(x)} - \frac{1}{2\sqrt{n}} h_n^\top \dot{\ell}_{\theta_0}(x)\sqrt{p_{\theta_0}(x)}$ satisfies $n \int r_n^2\,d\mu \to 0$, which immediately implies that the singular-part sum satisfies $n Q_{n,1}(\{p_{\theta_0} = 0\}) = n \int_{\{p_{\theta_0} = 0\}} r_n^2\,d\mu \to 0$.

Furthermore, writing $\tilde{W}_{n,i} = W_{n,i} - \frac{1}{\sqrt{n}} h_n^\top \dot{\ell}_{\theta_0}(X_i)$, QMD implies $n \mathbb{E}_{P_{\theta_0}}[\tilde{W}_{n,1}^2] \to 0$. Using the Hellinger expansion $\mathbb{E}_{P_{\theta_0}}[W_{n,1}] = -2\,d_{\mathrm{Hell}}(P_{\theta_0 + h_n/\sqrt{n}}, P_{\theta_0})^2 = -\frac{1}{4n} h^\top I_{\theta_0} h + o(n^{-1})$ together with $\mathbb{E}_{P_{\theta_0}}[\dot{\ell}_{\theta_0}] = 0$ and the i.i.d. central limit theorem / weak law of large numbers, one obtains $\sum_{i=1}^n W_{n,i} = h^\top \Delta_n - \frac{1}{4} h^\top I_{\theta_0} h + o_P(1) \xrightarrow{d} N(-\frac{1}{4} h^\top I_{\theta_0} h,\, h^\top I_{\theta_0} h)$, $\sum_{i=1}^n W_{n,i}^2 \xrightarrow{P} h^\top I_{\theta_0} h$, and $\max_{1 \le i \le n} P_{\theta_0}(|W_{n,i}| > \varepsilon) \to 0$. Applying Le Cam's second lemma yields $\log(dP_{\theta_0+h_n/\sqrt{n}}^{\otimes n}/dP_{\theta_0}^{\otimes n}) = \sum_{i=1}^n W_{n,i} - \frac{1}{4}\sum_{i=1}^n W_{n,i}^2 + o_P(1) = h^\top \Delta_n - \frac{1}{2} h^\top I_{\theta_0} h + o_P(1)$.

## Background

- [Local asymptotic normality of the log-likelihood ratio](../../../../hypothesis-testing/local-power-of-the-likelihood-ratio-test/tendsto-in-measure-log-likelihood-ratio.md): the classical one-dimensional Cramér $C^3$-envelope version.

## Depends on

- [Quadratic mean differentiability](quadratic-mean-differentiability.md)
- [Score centering and Hellinger expansion under quadratic mean differentiability](qmd-score-zero-mean-and-fisher-information.md)

## Proof depends on

- [Score centering and Hellinger expansion under quadratic mean differentiability](qmd-score-zero-mean-and-fisher-information.md)
- [Le Cam's second lemma](le-cam-second-lemma.md)

## Sources

- L. Le Cam, "Locally asymptotically normal families of distributions", *University of California Publications in Statistics* 3 (1960), 37–98.
- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Theorem 7.2, [DOI:10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256).
- E. L. Lehmann and J. P. Romano, *Testing Statistical Hypotheses*, 3rd ed., Springer, 2005, Theorem 12.2.3, [DOI:10.1007/0-387-27605-X](https://doi.org/10.1007/0-387-27605-X).
