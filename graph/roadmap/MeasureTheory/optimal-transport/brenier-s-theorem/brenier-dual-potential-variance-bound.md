# A variance bound for differences of dual Brenier potentials

**Theorem (Delalande and Mérigot, Theorem 2.1).** Let $\rho$ be a probability measure supported on a compact convex set $X\subset\mathbb R^d$, with Lebesgue density bounded between positive constants $m_\rho$ and $M_\rho$ on $X$. Let $\mu_0,\mu_1$ be probability measures on $\mathbb R^d$ with finite second moments. For $k=0,1$, let $\phi_k$ be a convex potential whose gradient is the quadratic optimal map from $\rho$ to $\mu_k$, and let $\psi_k(y)=\sup_{x\in X}(x\cdot y-\phi_k(x))$. Suppose $m_\phi\le\phi_k(x)\le M_\phi$ for both $k$ and all $x\in X$, with finite common bounds. Put $\eta=(\mu_0+\mu_1)/2$, and write $\operatorname{Var}_\eta(f)=\inf_{a\in\mathbb R}\int |f-a|^2\,d\eta$. There is a constant $C$ depending only on $d,m_\rho,M_\rho$ such that

$$2\operatorname{Var}_\eta(\psi_1-\psi_0)\le C(M_\phi-m_\phi)\int_{\mathbb R^d}(\psi_0-\psi_1)\,d(\mu_1-\mu_0).$$

## Depends on

- [Brenier's theorem](brenier.md), for the quadratic optimal maps and their convex potentials.

## Sources

- A. Delalande and Q. Mérigot, *Quantitative stability of optimal transport maps under variations of the target measure*, Duke Mathematical Journal 172 (2023), no. 17, <https://doi.org/10.1215/00127094-2022-0106>. [Authors' manuscript](https://arxiv.org/pdf/2103.05934v2), §2, Theorem 2.1, equation (2) and the limit in its proof (p. 16); §3, the displayed application in the proof of Corollary 3.2 (p. 17).
