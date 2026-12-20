# Conditional shifted-GOE Hessian law of the pure spherical p-spin model

At any point $\sigma \in S^{N-1}(\sqrt{N})$, the Riemannian gradient of the pure spherical $p$-spin Hamiltonian is independent of the value and Hessian, and conditioning on $H_{N,p}(\sigma) = N u$ makes the Riemannian Hessian a shifted $\mathrm{GOE}^{N-1}$ matrix.

Let $N \ge 2$ and $p \ge 2$, and let $H_{N, p}(\sigma)$ be the pure spherical $p$-spin Hamiltonian on $S^{N-1}(\sqrt{N})$ with covariance $\mathbb{E}[H_{N,p}(\sigma) H_{N,p}(\sigma')] = N R(\sigma, \sigma')^p$. Let $M_{N-1} \sim \mathrm{GOE}^{N-1}$ denote a real symmetric $(N-1) \times (N-1)$ Gaussian Orthogonal Ensemble matrix with independent entries on and above the diagonal having variances $\operatorname{Var}((M_{N-1})_{ii}) = \frac{1}{N - 1}$ and $\operatorname{Var}((M_{N-1})_{ij}) = \frac{1}{2(N - 1)}$ for $i \neq j$ (whose limiting empirical spectral measure is the semicircle law on $[-\sqrt{2}, \sqrt{2}]$).

**Lemma (Auffinger–Ben Arous–Černý, 2013, Lemma 3.2).** Fix any point $\sigma \in S^{N-1}(\sqrt{N})$ and any orthonormal basis of $T_\sigma S^{N-1}(\sqrt{N})$. Then:

1. (Value and gradient distributions.) $H_{N, p}(\sigma) \sim \mathcal{N}(0, N)$ and $\nabla_{\mathbb{S}} H_{N, p}(\sigma) \sim \mathcal{N}(0, p I_{N-1})$.

2. (Independence at a point.) The triple of random objects $\bigl(\nabla_{\mathbb{S}} H_{N, p}(\sigma),\ H_{N, p}(\sigma),\ P_\sigma (\nabla^2 H_{N,p}(\sigma)) P_\sigma\bigr)$ is mutually independent.

3. (Conditional shifted-GOE Hessian.) Conditionally on $\nabla_{\mathbb{S}} H_{N, p}(\sigma) = 0$ and $H_{N, p}(\sigma) = N u$ ($u \in \mathbb{R}$), the Riemannian Hessian $\nabla_{\mathbb{S}}^2 H_{N, p}(\sigma)$ has the exact distribution

$$
\nabla_{\mathbb{S}}^2 H_{N, p}(\sigma) \;\stackrel{d}{=}\; \sqrt{\frac{2 (N - 1)\, p (p - 1)}{N}}\, M_{N - 1} - p u\, I_{N - 1}
\;=\; \sqrt{\frac{2 (N - 1)\, p (p - 1)}{N}}\, \biggl(M_{N - 1} - u \sqrt{\frac{N}{N - 1}} \sqrt{\frac{p}{2(p - 1)}}\, I_{N - 1}\biggr).
$$

*Proof idea.* By $O(N)$-isotropy, take $\sigma = \sqrt{N}\, e_N$. Differentiating the covariance $N (\langle \sigma, \sigma'\rangle / N)^p$ at $\sigma = \sigma' = \sqrt{N}\, e_N$ in tangential directions $i, j \in \{1, \dots, N-1\}$ gives $\operatorname{Cov}(H_{N,p}, \partial_i H_{N,p}) = 0$, $\operatorname{Cov}(\partial_i H_{N,p}, \partial_j H_{N,p}) = p \delta_{ij}$, $\operatorname{Cov}(H_{N,p}, \partial_i \partial_j H_{N,p}) = 0$, $\operatorname{Cov}(\partial_k H_{N,p}, \partial_i \partial_j H_{N,p}) = 0$, and $\operatorname{Cov}(\partial_i \partial_j H_{N,p}, \partial_k \partial_\ell H_{N,p}) = \frac{p(p-1)}{N}(\delta_{ik}\delta_{j\ell} + \delta_{i\ell}\delta_{jk})$. Combining this with Euler's spherical Hessian shift $-\frac{p}{N} H_{N,p}(\sigma) I_{N-1}$ yields the shifted $\mathrm{GOE}^{N-1}$ law.

## Depends on

- [Pure spherical p-spin Hamiltonian and critical-point counters](pure-spherical-p-spin-hamiltonian.md): pure spherical $p$-spin Hamiltonian $H_{N,p}$ on $S^{N-1}(\sqrt{N})$
- [Riemannian gradient and Hessian on the sphere](riemannian-gradient-and-hessian-on-the-sphere.md): Euler spherical Hessian identity $\nabla_{\mathbb{S}}^2 H = P_\sigma \nabla^2 H P_\sigma - \frac{p}{N} H I_{N-1}$
- [Joint eigenvalue density of the Gaussian orthogonal and unitary ensembles](../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/gaussian-ensembles-joint-eigenvalue-density.md): Gaussian Orthogonal Ensemble (GOE) definition and joint eigenvalue density

## Proof depends on

- [Pure spherical p-spin Hamiltonian and critical-point counters](pure-spherical-p-spin-hamiltonian.md): exact covariance $N R(\sigma, \sigma')^p$ and Gaussianity of derivatives
- [Riemannian gradient and Hessian on the sphere](riemannian-gradient-and-hessian-on-the-sphere.md): projected ambient Hessian plus radial shift $-p u I_{N-1}$

## Sources

- A. Auffinger, G. Ben Arous, and J. Černý, "Random Matrices and Complexity of Spin Glasses", *Communications on Pure and Applied Mathematics* 66 (2013), 165–201, Lemma 3.2, [doi:10.1002/cpa.21422](https://doi.org/10.1002/cpa.21422).
