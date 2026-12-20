# Score centering and Hellinger expansion under quadratic mean differentiability

Under quadratic mean differentiability at an interior point $\theta_0 \in \Theta \subseteq \mathbb{R}^d$, the score $\dot{\ell}_{\theta_0}$ has mean zero, the Fisher information matrix $I_{\theta_0} = \mathbb{E}_{P_{\theta_0}}[\dot{\ell}_{\theta_0}\dot{\ell}_{\theta_0}^\top]$ is finite, and $d_{\mathrm{Hell}}(P_{\theta_0 + h}, P_{\theta_0})^2 = \frac{1}{8} h^\top I_{\theta_0} h + o(\|h\|^2)$.

Let $d \ge 1$, $\theta_0 \in \operatorname{int}(\Theta) \subseteq \mathbb{R}^d$, and assume $\{P_\theta : \theta \in \Theta\}$ is differentiable in quadratic mean at $\theta_0$ with score function $\dot{\ell}_{\theta_0} \in L^2(P_{\theta_0}; \mathbb{R}^d)$. Then:

1. $\mathbb{E}_{P_{\theta_0}}[\dot{\ell}_{\theta_0}] = \int_{\mathcal{X}} \dot{\ell}_{\theta_0}\,dP_{\theta_0} = 0 \in \mathbb{R}^d$.
2. The Fisher information matrix $I_{\theta_0} = \mathbb{E}_{P_{\theta_0}}[\dot{\ell}_{\theta_0} \dot{\ell}_{\theta_0}^\top] \in \mathbb{R}^{d \times d}$ has finite entries, is symmetric positive semidefinite, and equals $\operatorname{Cov}_{P_{\theta_0}}(\dot{\ell}_{\theta_0})$.
3. The squared Hellinger distance $d_{\mathrm{Hell}}(P, Q)^2 = \frac{1}{2} \int (\sqrt{dP/d\mu} - \sqrt{dQ/d\mu})^2 d\mu$ satisfies

$$
d_{\mathrm{Hell}}(P_{\theta_0 + h}, P_{\theta_0})^2 = \frac{1}{8} h^\top I_{\theta_0} h + o(\|h\|^2) \qquad \text{as } h \to 0.
$$

## Proof sketch

Write $s_h = \sqrt{p_{\theta_0 + h}}$ and $s_0 = \sqrt{p_{\theta_0}}$ in $L^2(\mu)$, and set $g_h = \frac{1}{2} h^\top \dot{\ell}_{\theta_0} s_0 \in L^2(\mu)$. Because $\|s_h\|_{L^2(\mu)}^2 = \int p_{\theta_0 + h}\,d\mu = 1 = \|s_0\|_{L^2(\mu)}^2$, expanding $\|s_h - s_0\|_{L^2(\mu)}^2 = 2 - 2\langle s_h, s_0 \rangle$ and substituting $s_h - s_0 = g_h + r_h$ with $\|r_h\|_{L^2(\mu)} = o(\|h\|)$ gives

$$
0 = \|s_h\|_{L^2(\mu)}^2 - \|s_0\|_{L^2(\mu)}^2 = 2\langle g_h, s_0 \rangle + 2\langle r_h, s_0 \rangle + \|s_h - s_0\|_{L^2(\mu)}^2 = h^\top \mathbb{E}_{P_{\theta_0}}[\dot{\ell}_{\theta_0}] + O(\|h\|^2) + o(\|h\|).
$$

Dividing by $t > 0$ along $h = t u$ ($u \in \mathbb{R}^d$) and letting $t \downarrow 0$ forces $u^\top \mathbb{E}_{P_{\theta_0}}[\dot{\ell}_{\theta_0}] = 0$ for all $u \in \mathbb{R}^d$, proving (1). Item (2) follows immediately from $\dot{\ell}_{\theta_0} \in L^2(P_{\theta_0}; \mathbb{R}^d)$ and (1). For (3), the reverse triangle inequality gives $\|s_h - s_0\|_{L^2(\mu)} = \|g_h\|_{L^2(\mu)} + o(\|h\|)$, so squaring yields $\int (s_h - s_0)^2 d\mu = \frac{1}{4} h^\top I_{\theta_0} h + o(\|h\|^2)$, and multiplying by $\frac{1}{2}$ yields $d_{\mathrm{Hell}}(P_{\theta_0 + h}, P_{\theta_0})^2 = \frac{1}{8} h^\top I_{\theta_0} h + o(\|h\|^2)$.

## Depends on

- [Quadratic mean differentiability](quadratic-mean-differentiability.md)
- [Hellinger distance](../../../../convergence-of-measures/distances-between-probability-measures/hellinger-distance/hellinger-dist.md)
- [Fisher information](../../fisher-information-and-the-cram-r-rao-bound/fisher-information.md)

## Proof depends on

- [Quadratic mean differentiability](quadratic-mean-differentiability.md)
- [Hellinger distance](../../../../convergence-of-measures/distances-between-probability-measures/hellinger-distance/hellinger-dist.md)

## Sources

- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Section 7.2 and Lemma 7.6, [DOI:10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256).
- E. L. Lehmann and J. P. Romano, *Testing Statistical Hypotheses*, 3rd ed., Springer, 2005, Lemma 12.2.1, [DOI:10.1007/0-387-27605-X](https://doi.org/10.1007/0-387-27605-X).
