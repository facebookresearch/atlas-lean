# Wasserstein stability of Brenier potentials in variance

**Theorem (Delalande and Mérigot, Corollary 3.2, Wasserstein estimate).** Let $\rho$ be a probability measure supported on a compact convex set $X\subset\mathbb R^d$, with Lebesgue density bounded between positive constants $m_\rho$ and $M_\rho$ on $X$. Let $\mu_0,\mu_1$ be probability measures on $\mathbb R^d$ with finite second moments. For $k=0,1$, let $\phi_k$ be a convex potential whose gradient is the quadratic optimal map from $\rho$ to $\mu_k$. Suppose $m_\phi\le\phi_k(x)\le M_\phi$ for both $k$ and all $x\in X$, with finite common bounds. Then for a constant $C$ depending only on $d,m_\rho,M_\rho$,

$$\operatorname{Var}_\rho(\phi_1-\phi_0)\le C\operatorname{diam}(X)(M_\phi-m_\phi)W_1(\mu_0,\mu_1).$$

Here $\operatorname{Var}_\rho(f)=\inf_{a\in\mathbb R}\int |f-a|^2\,d\rho$, $\operatorname{diam}(X)$ is the Euclidean diameter of $X$, and $W_1$ is the infimum of the mean Euclidean distance over couplings of the two measures.

## Proof

Define $\psi_k(y)=\sup_{x\in X}(x\cdot y-\phi_k(x))$. The subgradients of each $\psi_k$ lie in $X$, so their difference $\psi_0-\psi_1$ has Lipschitz constant at most $\operatorname{diam}(X)$. Kantorovich–Rubinstein duality therefore bounds its integral against $\mu_1-\mu_0$ by $\operatorname{diam}(X)W_1(\mu_0,\mu_1)$. The dual variance bound and the primal-to-dual comparison give the stated inequality.

## Depends on

- [Brenier's theorem](brenier.md).
- [Wasserstein distance](../wasserstein-distances/wasserstein-distance/wasserstein.md), in the first-order specialization.

## Proof depends on

- [A variance bound for differences of dual Brenier potentials](brenier-dual-potential-variance-bound.md).
- [Primal-to-dual variance comparison for convex transport potentials](brenier-primal-dual-variance-comparison.md).

## Sources

- A. Delalande and Q. Mérigot, *Quantitative stability of optimal transport maps under variations of the target measure*, Duke Mathematical Journal 172 (2023), no. 17, <https://doi.org/10.1215/00127094-2022-0106>. [Authors' manuscript](https://arxiv.org/pdf/2103.05934v2), §3, Corollary 3.2 and the Wasserstein part of its proof (p. 17).
