# Fixed-point characterization and Bures–Wasserstein Gaussian barycenters

When at least one marginal has a bounded density (so $\bar{\mu} \ll \mathcal{L}^d$), the unique Wasserstein barycenter $\bar{\mu}$ satisfies the fixed-point equation $\sum_i \lambda_i T_{\bar{\mu} \to \mu_i} = \operatorname{id}$, and for nondegenerate Gaussians $\mathcal{N}(m_i, \Sigma_i)$ it is the Gaussian $\mathcal{N}(\bar{m}, \bar{\Sigma})$ solving the Bures–Wasserstein matrix fixed-point equation.

**Theorem (Agueh–Carlier, 2011; Álvarez-Esteban–del Barrio–Cuesta-Albertos–Matrán, 2016).** Let $\mu_1, \dots, \mu_K \in \mathcal{P}_2(\mathbb{R}^d)$ and let $\lambda_1, \dots, \lambda_K > 0$ satisfy $\sum_{i=1}^K \lambda_i = 1$.

1. **Brenier fixed-point equation:** Suppose at least one $\mu_i$ has a bounded density with respect to $\mathcal{L}^d$ (so that the unique Wasserstein barycenter $\bar{\mu}$ satisfies $\bar{\mu} \ll \mathcal{L}^d$ by [Agueh–Carlier regularity](agueh-carlier-barycenter-existence-and-uniqueness.md)), and let $T_{\bar{\mu} \to \mu_i} = \nabla \psi_i$ be the unique Brenier optimal transport map pushing $\bar{\mu}$ forward to $\mu_i$. Then $\bar{\mu}$ satisfies the **barycenter fixed-point equation**

$$
\sum_{i=1}^K \lambda_i T_{\bar{\mu} \to \mu_i}(x) = x \qquad \text{for } \bar{\mu}\text{-a.e. } x \in \mathbb{R}^d
$$

(equivalently, the fixed-point map $G(\mu) := \bigl(\sum_{i=1}^K \lambda_i T_{\mu \to \mu_i}\bigr)_\# \mu$ fixes $\bar{\mu}$).
2. **Gaussian / Bures–Wasserstein barycenter:** If each $\mu_i = \mathcal{N}(m_i, \Sigma_i)$ is a nondegenerate Gaussian measure on $\mathbb{R}^d$ with mean $m_i \in \mathbb{R}^d$ and symmetric positive definite covariance $\Sigma_i \in \mathbb{S}^d_{++}$, then the unique $2$-Wasserstein barycenter is the Gaussian measure $\bar{\mu} = \mathcal{N}(\bar{m}, \bar{\Sigma})$ with mean $\bar{m} = \sum_{i=1}^K \lambda_i m_i$ and unique symmetric positive definite covariance matrix $\bar{\Sigma} \in \mathbb{S}^d_{++}$ solving the **Bures–Wasserstein fixed-point equation**

$$
\bar{\Sigma} = \sum_{i=1}^K \lambda_i \bigl(\bar{\Sigma}^{1/2} \Sigma_i \bar{\Sigma}^{1/2}\bigr)^{1/2}.
$$

**Proof sketch.** By Jensen's inequality on the map $S(x) := \sum_i \lambda_i T_{\bar{\mu} \to \mu_i}(x)$, pushing $\bar{\mu}$ forward to $G(\bar{\mu}) = S_\# \bar{\mu}$ strictly reduces the barycenter objective $B(\cdot)$ unless $S(x) = x$ $\bar{\mu}$-a.e., giving (1). For Gaussians $\mathcal{N}(0, \Sigma)$ and $\mathcal{N}(0, \Sigma_i)$, the unique Brenier map is the linear map $T_{\Sigma \to \Sigma_i}(x) = \Sigma^{-1/2}(\Sigma^{1/2} \Sigma_i \Sigma^{1/2})^{1/2} \Sigma^{-1/2} x$; imposing $\sum_i \lambda_i T_{\bar{\Sigma} \to \Sigma_i} = I_d$ and pre-/post-multiplying by $\bar{\Sigma}^{1/2}$ produces the Bures–Wasserstein equation (2), whose unique solution in $\mathbb{S}^d_{++}$ is established by Agueh–Carlier (Theorem 6.1).

## Depends on

- [Agueh–Carlier existence and uniqueness of Wasserstein barycenters](agueh-carlier-barycenter-existence-and-uniqueness.md)
- [Brenier's theorem](../brenier-s-theorem/brenier.md)

## Proof depends on

- [Agueh–Carlier existence and uniqueness of Wasserstein barycenters](agueh-carlier-barycenter-existence-and-uniqueness.md)
- [Multimarginal and Legendre-dual characterizations of Wasserstein barycenters](barycenter-multimarginal-and-dual-characterization.md)
- [Brenier's theorem](../brenier-s-theorem/brenier.md)

## Sources

- M. Agueh and G. Carlier, [*Barycenters in the Wasserstein space*](https://doi.org/10.1137/100805741), SIAM J. Math. Anal. 43(2) (2011), 904–924: Section 6, Theorem 6.1 (centered case).
- P. C. Álvarez-Esteban, E. del Barrio, J. A. Cuesta-Albertos, and C. Matrán, [*A fixed-point approach to barycenters in Wasserstein space*](https://doi.org/10.1016/j.jmaa.2016.04.045), J. Math. Anal. Appl. 441(2) (2016), 744–762: Section 2, Theorem 2.4, and Section 3, Proposition 3.3.
