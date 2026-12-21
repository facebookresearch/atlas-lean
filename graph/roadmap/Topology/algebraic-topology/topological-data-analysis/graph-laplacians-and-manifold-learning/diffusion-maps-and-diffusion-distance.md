# Diffusion maps and spectral identity for diffusion distance

For a finite reversible Markov chain with transition matrix $P$ and stationary distribution $\pi$, the diffusion distance $D_t(x, y)$ at integer time $t \ge 1$ equals the Euclidean distance between the diffusion-map embeddings $\Psi_t(x)$ and $\Psi_t(y)$ formed by the scaled right eigenvectors of $P$.

Let $V = \{1, \dots, n\}$ be a finite state space with a symmetric nonnegative weight matrix $W_{ij} = W_{ji} \ge 0$ having strictly positive degrees $d_i = \sum_{j=1}^n W_{ij} > 0$, reversible transition matrix $P = D^{-1} W$ (such as the finite-sample [Coifman–Lafon Markov operator](coifman-lafon-anisotropic-diffusion-kernel.md)), and stationary distribution $\pi_i = d_i / \sum_{k=1}^n d_k > 0$. Because $S = D^{1/2} P D^{-1/2} = D^{-1/2} W D^{-1/2}$ is real symmetric, $P$ has real eigenvalues $1 = \lambda_0 \ge \lambda_1 \ge \dots \ge \lambda_{n-1} \ge -1$ (all nonnegative whenever $W$ is positive semidefinite, as for the Gaussian kernel) with right eigenvectors $\psi_0, \psi_1, \dots, \psi_{n-1}$ orthonormal in $L^2(V, \pi)$ ($\sum_{z=1}^n \psi_r(z)\psi_s(z)\pi_z = \delta_{rs}$, $\psi_0 \equiv 1$) and biorthogonal left eigenvectors $\phi_r(z) = \pi_z \psi_r(z)$.

For integer diffusion time $t \ge 1$, let $p_t(x, z) = (P^t)_{xz}$ and define the *diffusion distance* $D_t(x, y) \ge 0$ and the *diffusion map* $\Psi_t \colon V \to \mathbb{R}^{n-1}$ by

$$D_t(x, y)^2 = \sum_{z=1}^n \frac{\bigl(p_t(x, z) - p_t(y, z)\bigr)^2}{\pi_z}, \qquad \Psi_t(x) = \bigl(\lambda_1^t \psi_1(x),\; \lambda_2^t \psi_2(x),\; \dots,\; \lambda_{n-1}^t \psi_{n-1}(x)\bigr).$$

Then for all $x, y \in V$ and every integer $t \ge 1$, the diffusion distance equals the Euclidean distance in diffusion-map coordinates:

$$D_t(x, y)^2 = \sum_{j=1}^{n-1} \lambda_j^{2t}\bigl(\psi_j(x) - \psi_j(y)\bigr)^2 = \bigl\|\Psi_t(x) - \Psi_t(y)\bigr\|_2^2.$$

## Depends on

- [Coifman–Lafon anisotropic diffusion kernel and Markov operator](coifman-lafon-anisotropic-diffusion-kernel.md)
- [Random Walk](../../../../GraphTheory/algebraic-graph-theory/graph-spectra/laplacian-scores-of-weighted-graph-signals/random-walk.md)
- [Normalized](../../../../GraphTheory/algebraic-graph-theory/graph-spectra/laplacian-scores-of-weighted-graph-signals/normalized.md)

## Proof depends on

- [Coifman–Lafon anisotropic diffusion kernel and Markov operator](coifman-lafon-anisotropic-diffusion-kernel.md)
- [The Laplacian of nonnegative weights is positive semidefinite](../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/pos-semidef-laplacian.md)

## Sources

- R. R. Coifman and S. Lafon, [Diffusion maps](https://doi.org/10.1016/j.acha.2006.04.006), *Applied and Computational Harmonic Analysis* 21 (2006), 5–30, §2.2, Proposition 1 and Equation (4) (pp. 8–10).
