# Multimarginal and Legendre-dual characterizations of Wasserstein barycenters

The Wasserstein barycenter problem is equivalent to a multimarginal optimal transport problem with variance cost and to a convex dual problem over continuous potentials whose infimal convolution is nonpositive.

**Theorem (Agueh–Carlier, 2011).** Let $\mu_1, \dots, \mu_K \in \mathcal{P}_2(\mathbb{R}^d)$ and let $\lambda_1, \dots, \lambda_K > 0$ satisfy $\sum_{i=1}^K \lambda_i = 1$. Define the barycentric averaging map $T(x_1, \dots, x_K) := \sum_{i=1}^K \lambda_i x_i$ and the multimarginal variance cost

$$
c(x_1, \dots, x_K) := \sum_{i=1}^K \lambda_i \bigl|x_i - T(x_1, \dots, x_K)\bigr|^2 = \frac{1}{2} \sum_{i, j = 1}^K \lambda_i \lambda_j |x_i - x_j|^2.
$$

1. **Multimarginal equivalence:** If every $\mu_i$ gives zero mass to Borel sets of Hausdorff dimension $\le d - 1$ (in particular, if every $\mu_i \ll \mathcal{L}^d$), then the infimal barycenter value equals the multimarginal optimal transport value:

$$
\min_{\mu \in \mathcal{P}_2(\mathbb{R}^d)} \sum_{i=1}^K \lambda_i W_2^2(\mu, \mu_i) = \min_{\gamma \in \Pi(\mu_1, \dots, \mu_K)} \int_{(\mathbb{R}^d)^K} c(x_1, \dots, x_K)\, d\gamma(x_1, \dots, x_K),
$$

and if $\gamma^* \in \Pi(\mu_1, \dots, \mu_K)$ is optimal for the multimarginal problem, then $\bar{\mu} := T_\# \gamma^*$ is a Wasserstein barycenter of $(\mu_1, \dots, \mu_K)$.
2. **Convex dual formulation:** The optimal value equals

$$
\sup \left\{ \sum_{i=1}^K \int_{\mathbb{R}^d} S_{\lambda_i} f_i(x_i)\, d\mu_i(x_i) : f_i \in C(\mathbb{R}^d),\ \lim_{|x| \to \infty} \frac{f_i(x)}{1 + |x|^2} = 0,\ \sum_{i=1}^K f_i(y) = 0 \text{ for all } y \in \mathbb{R}^d \right\},
$$

where $(S_{\lambda_i} f_i)(x) := \inf_{y \in \mathbb{R}^d} \bigl(\lambda_i |x - y|^2 - f_i(y)\bigr)$ is the infimal convolution of $f_i$ with $\lambda_i |\cdot|^2$.

**Proof sketch.** For any $\gamma \in \Pi(\mu_1, \dots, \mu_K)$ and $\mu = T_\# \gamma$, each marginal pair $(T, \pi_i)_\# \gamma$ belongs to $\Pi(\mu, \mu_i)$, giving $\sum_i \lambda_i W_2^2(\mu, \mu_i) \le \int c\, d\gamma$; conversely, gluing optimal couplings $\pi_i \in \Pi(\bar{\mu}, \mu_i)$ along the common barycenter marginal $\bar{\mu}$ yields $\gamma \in \Pi(\mu_1, \dots, \mu_K)$ attaining $\int c\, d\gamma \le \sum_i \lambda_i W_2^2(\bar{\mu}, \mu_i)$ because $y = T(x_1, \dots, x_K)$ minimizes $\sum_i \lambda_i |x_i - y|^2$. Applying Kantorovich duality to each $W_2^2(\mu, \mu_i)$ and exchanging $\min_\mu$ and $\sup_{(f_i)}$ yields the dual problem (2).

## Depends on

- [Wasserstein barycenter of probability measures](wasserstein-barycenter-definition.md)
- [Agueh–Carlier existence and uniqueness of Wasserstein barycenters](agueh-carlier-barycenter-existence-and-uniqueness.md)
- [Kantorovich duality for lower semicontinuous costs](../kantorovich-duality/kantorovich-duality-lsc.md)

## Proof depends on

- [Agueh–Carlier existence and uniqueness of Wasserstein barycenters](agueh-carlier-barycenter-existence-and-uniqueness.md)
- [Kantorovich duality for lower semicontinuous costs](../kantorovich-duality/kantorovich-duality-lsc.md)

## Sources

- M. Agueh and G. Carlier, [*Barycenters in the Wasserstein space*](https://doi.org/10.1137/100805741), SIAM J. Math. Anal. 43(2) (2011), 904–924: Proposition 2.2 and Proposition 4.2.
