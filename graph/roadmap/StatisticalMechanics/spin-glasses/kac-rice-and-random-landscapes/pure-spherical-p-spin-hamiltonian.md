# Pure spherical p-spin Hamiltonian and critical-point counters

The pure spherical $p$-spin Hamiltonian $H_{N,p}$ on $S^{N-1}(\sqrt{N})$ is a homogeneous degree-$p$ Gaussian polynomial with covariance $N R(\sigma, \sigma')^p$, whose critical points at energy set $N B$ and Morse index $k$ are counted by $\mathrm{Crt}_{N,k}(B)$.

Let $N \ge 2$ and $p \ge 2$ be integers.

**Definition.**

1. (Pure spherical $p$-spin Hamiltonian.) The *pure spherical $p$-spin Hamiltonian* on $S^{N-1}(\sqrt{N})$ is the homogeneous degree-$p$ random polynomial

$$
H_{N, p}(\sigma) := \frac{1}{N^{(p - 1)/2}} \sum_{i_1, \dots, i_p = 1}^{N} J_{i_1 \dots i_p}\, \sigma_{i_1} \cdots \sigma_{i_p},
\qquad \sigma \in S^{N-1}(\sqrt{N}),
$$

with i.i.d. standard Gaussian couplings $J_{i_1 \dots i_p} \sim \mathcal{N}(0, 1)$, so that $\mathbb{E}[H_{N,p}(\sigma) H_{N,p}(\sigma')] = N R(\sigma, \sigma')^p$. Equivalently, setting $x = \sigma / \sqrt{N} \in S^{N-1}(1)$, the normalized intensive energy field $h_{N,p}(x) := N^{-1} H_{N,p}(\sqrt{N}\, x)$ has covariance $N^{-1} \langle x, x' \rangle^p$.

2. (Morse index and critical-point counters.) Write $\nabla_{\mathbb{S}} H_{N,p}(\sigma)$ and $\nabla_{\mathbb{S}}^2 H_{N,p}(\sigma)$ for the Riemannian gradient and Riemannian Hessian of $H_{N,p}$ restricted to $S^{N-1}(\sqrt{N})$, and let $i(\nabla_{\mathbb{S}}^2 H_{N,p}(\sigma)) \in \{0, 1, \dots, N - 1\}$ denote the *Morse index* (the number of strictly negative eigenvalues of $\nabla_{\mathbb{S}}^2 H_{N,p}(\sigma)$). For any Borel set $B \subset \mathbb{R}$ and integer $0 \le k \le N - 1$, define the random counts of index-$k$ and total stationary points with intensive energy density $H_{N,p}(\sigma) / N \in B$:

$$
\operatorname{Crt}_{N, k}(B) := \sum_{\sigma \in S^{N-1}(\sqrt{N}) :\, \nabla_{\mathbb{S}} H_{N,p}(\sigma) = 0} \mathbf{1}\bigl\{H_{N,p}(\sigma) \in N B\bigr\}\, \mathbf{1}\bigl\{i\bigl(\nabla_{\mathbb{S}}^2 H_{N,p}(\sigma)\bigr) = k\bigr\},
$$

$$
\operatorname{Crt}_{N}(B) := \sum_{k = 0}^{N - 1} \operatorname{Crt}_{N, k}(B) = \sum_{\sigma \in S^{N-1}(\sqrt{N}) :\, \nabla_{\mathbb{S}} H_{N,p}(\sigma) = 0} \mathbf{1}\bigl\{H_{N,p}(\sigma) \in N B\bigr\}.
$$

For $u \in \mathbb{R}$, write $\operatorname{Crt}_{N, k}(u) := \operatorname{Crt}_{N, k}((-\infty, u))$ and $\operatorname{Crt}_N(u) := \operatorname{Crt}_N((-\infty, u))$. Index $k = 0$ counts local minima; index $k = N - 1$ counts local maxima.

## Depends on

- [Isotropic Gaussian random fields on the high-dimensional sphere](isotropic-gaussian-fields-on-the-sphere.md): isotropic Gaussian random field on $S^{N-1}(\sqrt{N})$ with $\xi(t) = t^p$

## Proof depends on

None.

## Sources

- A. Auffinger, G. Ben Arous, and J. Černý, "Random Matrices and Complexity of Spin Glasses", *Communications on Pure and Applied Mathematics* 66 (2013), 165–201, §1, Eqs. (1.1)–(1.4), [doi:10.1002/cpa.21422](https://doi.org/10.1002/cpa.21422).
