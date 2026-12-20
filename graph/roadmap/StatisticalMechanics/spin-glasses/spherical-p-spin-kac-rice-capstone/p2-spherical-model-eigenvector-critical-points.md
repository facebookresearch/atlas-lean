# Eigenvector classification of critical points in the spherical 2-spin model

For the quadratic form $H_{N,2}(\sigma) = \frac{1}{2}\langle \sigma, M \sigma\rangle$ on $S^{N-1}(\sqrt{N})$ with a real symmetric matrix $M$ having simple eigenvalues, the stationary points are exactly the $2N$ scaled normalized eigenvectors $\pm \sqrt{N} v_k$.

Let $N \ge 2$, and consider the pure spherical $2$-spin Hamiltonian on $S^{N-1}(\sqrt{N})$:

$$
H_{N, 2}(\sigma) = \frac{1}{\sqrt{N}} \sum_{i, j = 1}^{N} J_{ij}\, \sigma_i \sigma_j = \frac{1}{2} \langle \sigma, M \sigma \rangle,
\qquad
M_{ij} := \frac{J_{ij} + J_{ji}}{\sqrt{N}} = 2\, (W_N)_{ij},
$$

where $J_{ij} \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, 1)$, so $M$ is a real symmetric matrix with $W_N = \frac{1}{2} M \sim \mathrm{GOE}^N$ (having $\operatorname{Var}((W_N)_{ii}) = 1/N$, $\operatorname{Var}((W_N)_{ij}) = 1/(2N)$ for $i \neq j$, and limiting semicircle support $[-\sqrt{2}, \sqrt{2}]$).

**Theorem (Exact eigenvector classification for $p = 2$).** Let $M$ be any real symmetric $N \times N$ matrix whose eigenvalues $\lambda_1 < \lambda_2 < \dots < \lambda_N$ are all distinct, with corresponding orthonormal eigenvectors $v_1, \dots, v_N \in S^{N-1}(1)$. Then:

1. (Exact set of $2N$ critical points.) A vector $\sigma \in S^{N-1}(\sqrt{N})$ satisfies $\nabla_{\mathbb{S}} H_{N, 2}(\sigma) = 0$ if and only if $M \sigma = \mu \sigma$ for some $\mu \in \mathbb{R}$, hence if and only if

$$
\sigma \in \bigl\{\pm \sqrt{N}\, v_k : k = 1, 2, \dots, N\bigr\}.
$$

In particular, $H_{N, 2}$ has **exactly** $2N$ critical points on $S^{N-1}(\sqrt{N})$: $\operatorname{Crt}_N(\mathbb{R}) = 2N$.

2. (Exact critical values and Morse indices.) At $\sigma = \pm \sqrt{N}\, v_k$, the intensive energy density is $N^{-1} H_{N, 2}(\pm \sqrt{N}\, v_k) = \frac{1}{2}\lambda_k = \lambda_k(W_N)$, and the Riemannian Hessian on $T_\sigma S^{N-1}(\sqrt{N}) = v_k^\perp$ is

$$
\nabla_{\mathbb{S}}^2 H_{N, 2}(\pm \sqrt{N}\, v_k) = \bigl(M - \lambda_k I_N\bigr)\big|_{v_k^\perp},
$$

whose eigenvalues are $\{\lambda_j - \lambda_k : j \neq k\}$. Consequently, every critical point is non-degenerate, $\pm \sqrt{N}\, v_k$ has Morse index exactly $k - 1$, and for each $k \in \{0, 1, \dots, N - 1\}$ there are exactly $\operatorname{Crt}_{N, k}(\mathbb{R}) = 2$ critical points of index $k$ (in particular, only $2$ local minima $\pm \sqrt{N}\, v_1$, both global, and no spurious local minima).

3. (Almost-sure simplicity for GOE.) For $W_N \sim \mathrm{GOE}^N$, the discriminant $\prod_{1 \le i < j \le N} (\lambda_j - \lambda_i)^2$ is a non-identically-zero polynomial in the Gaussian entries (equivalently the Vandermonde density vanishes on the diagonal), so $M = 2 W_N$ has simple eigenvalues almost surely and $\operatorname{Crt}_N(\mathbb{R}) = 2N$ holds almost surely.

## Depends on

- [Pure spherical p-spin Hamiltonian and critical-point counters](../kac-rice-and-random-landscapes/pure-spherical-p-spin-hamiltonian.md): pure spherical $p$-spin Hamiltonian $H_{N,p}$ specialized to $p = 2$
- [Riemannian gradient and Hessian on the sphere](../kac-rice-and-random-landscapes/riemannian-gradient-and-hessian-on-the-sphere.md): spherical gradient $\nabla_{\mathbb{S}} H_{N,2}(\sigma) = M\sigma - N^{-1}\langle\sigma, M\sigma\rangle\sigma$ and Hessian formulas
- [Joint eigenvalue density of the Gaussian orthogonal and unitary ensembles](../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/gaussian-ensembles-joint-eigenvalue-density.md): almost-sure simplicity of $\mathrm{GOE}^N$ eigenvalues

## Proof depends on

- [Riemannian gradient and Hessian on the sphere](../kac-rice-and-random-landscapes/riemannian-gradient-and-hessian-on-the-sphere.md): Lagrange-multiplier equivalence $\nabla_{\mathbb{S}}(\frac{1}{2}\langle\sigma, M\sigma\rangle) = 0 \iff M\sigma = \mu\sigma$ and restriction of $M - \lambda_k I$ to $v_k^\perp$
- [Joint eigenvalue density of the Gaussian orthogonal and unitary ensembles](../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/gaussian-ensembles-joint-eigenvalue-density.md): zero Lebesgue measure of repeated eigenvalues under the $\mathrm{GOE}^N$ joint eigenvalue density

## Sources

- A. Auffinger, G. Ben Arous, and J. Černý, "Random Matrices and Complexity of Spin Glasses", *Communications on Pure and Applied Mathematics* 66 (2013), 165–201, §2.1 and Remark 2.3, [doi:10.1002/cpa.21422](https://doi.org/10.1002/cpa.21422).
- Y. V. Fyodorov and P. Le Doussal, "Topology Trivialization and Large Deviations for the Minimum in the Simplest Random Optimization", *Journal of Statistical Physics* 154 (2014), 466–490, §2, [doi:10.1007/s10955-013-0838-1](https://doi.org/10.1007/s10955-013-0838-1).
