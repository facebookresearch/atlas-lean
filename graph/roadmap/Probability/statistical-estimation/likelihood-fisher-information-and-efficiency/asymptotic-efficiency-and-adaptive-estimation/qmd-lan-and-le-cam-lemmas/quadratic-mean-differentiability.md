# Quadratic mean differentiability

Quadratic mean differentiability (QMD) of a dominated parametric model $\{P_\theta : \theta \in \Theta \subseteq \mathbb{R}^d\}$ at an interior point $\theta_0$ is $L^2$-differentiability of the square-root densities $\theta \mapsto \sqrt{p_\theta}$ with score function $\dot{\ell}_{\theta_0} \in L^2(P_{\theta_0}; \mathbb{R}^d)$.

Let $d \ge 1$, let $\Theta \subseteq \mathbb{R}^d$, let $\theta_0 \in \operatorname{int}(\Theta)$, and let $\mathcal{E} = (\mathcal{X}, \mathcal{A}, \{P_\theta : \theta \in \Theta\})$ be a statistical experiment dominated by a $\sigma$-finite measure $\mu$ on $(\mathcal{X}, \mathcal{A})$, with measurable densities $p_\theta = dP_\theta / d\mu : \mathcal{X} \to [0, \infty)$. The model $\{P_\theta : \theta \in \Theta\}$ is *differentiable in quadratic mean* (QMD) at $\theta_0$ with *score function* $\dot{\ell}_{\theta_0} \in L^2(P_{\theta_0}; \mathbb{R}^d)$ if

$$
\int_{\mathcal{X}} \left(\sqrt{p_{\theta_0 + h}(x)} - \sqrt{p_{\theta_0}(x)} - \frac{1}{2} h^\top \dot{\ell}_{\theta_0}(x) \sqrt{p_{\theta_0}(x)}\right)^2 \mu(dx) = o(\|h\|^2) \qquad \text{as } h \to 0 \text{ in } \mathbb{R}^d.
$$

Because replacing $\mu$ by another $\sigma$-finite dominating measure $\nu$ multiplies every square-root density by $\sqrt{d\mu/d\nu}$ (on a common dominating support), the $L^2$-integral and the $P_{\theta_0}$-equivalence class of $\dot{\ell}_{\theta_0}$ are independent of the choice of $\mu$.

## Depends on

- [Statistical experiment and dominated experiment](../../../minimax-lower-bounds/comparison-of-statistical-experiments/statistical-experiments-and-decision-risk/statistical-experiment.md)

## Proof depends on

None.

## Sources

- L. Le Cam, "On the assumptions used to prove asymptotic normality of maximum likelihood estimates", *Annals of Mathematical Statistics* 41(3) (1970), 802–828, [DOI:10.1214/aoms/1177696960](https://doi.org/10.1214/aoms/1177696960).
- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Definition 7.1 and Section 7.2, [DOI:10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256).
- E. L. Lehmann and J. P. Romano, *Testing Statistical Hypotheses*, 3rd ed., Springer, 2005, Definition 12.2.1, [DOI:10.1007/0-387-27605-X](https://doi.org/10.1007/0-387-27605-X).
