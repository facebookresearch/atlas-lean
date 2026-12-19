# Agueh–Carlier existence and uniqueness of Wasserstein barycenters

Any weighted family of probability measures in $\mathcal{P}_2(\mathbb{R}^d)$ admits a $2$-Wasserstein barycenter, which is unique and has bounded density whenever at least one input marginal has a bounded density.

**Theorem (Agueh–Carlier, 2011).** Let $\mu_1, \dots, \mu_K \in \mathcal{P}_2(\mathbb{R}^d)$ and let $\lambda_1, \dots, \lambda_K > 0$ satisfy $\sum_{i=1}^K \lambda_i = 1$.

1. **Existence:** There exists at least one [Wasserstein barycenter](wasserstein-barycenter-definition.md) $\bar{\mu} \in \mathcal{P}_2(\mathbb{R}^d)$ minimizing $B(\mu) = \sum_{i=1}^K \lambda_i W_2^2(\mu, \mu_i)$.
2. **Uniqueness under absolute continuity:** If at least one marginal $\mu_{i_0}$ gives zero mass to Borel sets of Hausdorff dimension $\le d - 1$ (in particular, if $\mu_{i_0} \ll \mathcal{L}^d$), then the Wasserstein barycenter $\bar{\mu}$ is **unique**.
3. **$L^\infty$ density bound:** Let $I_\infty := \{i \in \{1, \dots, K\} : \mu_i = f_i\, \mathcal{L}^d \text{ with } f_i \in L^\infty(\mathbb{R}^d)\}$. If $I_\infty$ is nonempty, then the unique barycenter $\bar{\mu}$ is absolutely continuous with respect to $\mathcal{L}^d$ with a bounded density $\bar{f} \in L^\infty(\mathbb{R}^d)$ satisfying

$$
\|\bar{f}\|_{L^\infty(\mathbb{R}^d)} \le \min_{i \in I_\infty} \lambda_i^{-d}\, \|f_i\|_{L^\infty(\mathbb{R}^d)}.
$$

**Proof sketch.** Tightness of a minimizing sequence $(\mu^{(n)})$ follows from the uniform second-moment bound $\int |x|^2\, d\mu^{(n)} \le C(B(\mu^{(n)}) + \sum_i \lambda_i \int |x|^2\, d\mu_i)$, and weak lower semicontinuity of $W_2^2$ gives existence. For (2), $W_2^2(\cdot, \mu_{i_0})$ is strictly convex along generalized geodesics (indeed strictly convex in the linear mixture whenever $\mu_{i_0}$ does not charge Borel sets of Hausdorff dimension $\le d - 1$ because the Brenier potential from $\mu_{i_0}$ is unique), forcing a unique minimizer. For (3), the multimarginal optimal transport representation pushes forward an optimal multimarginal plan by the barycenter map $T(x_1, \dots, x_K) = \sum_i \lambda_i x_i$; fixing $(x_j)_{j \ne i}$ for any $i \in I_\infty$ rescales $x_i$ by $\lambda_i$, dividing the density by $\lambda_i^d$ and yielding the $L^\infty$ bound.

## Depends on

- [Wasserstein barycenter of probability measures](wasserstein-barycenter-definition.md)
- [Brenier's theorem](../brenier-s-theorem/brenier.md)

## Proof depends on

- [Wasserstein barycenter of probability measures](wasserstein-barycenter-definition.md)
- [Brenier's theorem](../brenier-s-theorem/brenier.md)
- [Existence of an optimal transport plan](../monge-kantorovich-existence-theorem/monge-kantorovich-exists.md)

## Sources

- M. Agueh and G. Carlier, [*Barycenters in the Wasserstein space*](https://doi.org/10.1137/100805741), SIAM J. Math. Anal. 43(2) (2011), 904–924: Propositions 2.3 and 3.5, Theorem 5.1, and Remark 5.2.
