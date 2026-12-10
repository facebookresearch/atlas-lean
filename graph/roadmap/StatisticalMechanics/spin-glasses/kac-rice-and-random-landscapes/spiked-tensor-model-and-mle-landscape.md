# Spiked Gaussian tensor model and maximum-likelihood landscape

The rank-one spiked Gaussian $p$-tensor model observes $\mathbf{Y} = \lambda u^{\otimes p} + (2N)^{-1/2}\mathbf{W}$ for an unknown unit vector $u \in S^{N-1}(1)$, whose maximum-likelihood objective $f(\sigma) = \langle \mathbf{Y}, \sigma^{\otimes p}\rangle$ is a spiked spherical $p$-spin landscape.

Let $N \ge 2$ and $p \ge 3$ be integers, let $u \in S^{N-1}(1) := \{x \in \mathbb{R}^N : \|x\|_2 = 1\}$ be an unknown planted unit signal vector, and let $\lambda \ge 0$ be the signal-to-noise ratio (SNR). Let $\mathbf{G} \in (\mathbb{R}^N)^{\otimes p}$ have i.i.d. $\mathcal{N}(0, 1)$ entries, and let $\mathbf{W} \in (\mathbb{R}^N)^{\otimes p}$ be its symmetrization $\mathbf{W}_{i_1 \dots i_p} = \frac{1}{p!} \sum_{\pi \in S_p} \mathbf{G}_{i_{\pi(1)} \dots i_{\pi(p)}}$ (note that $\langle \mathbf{W}, \sigma^{\otimes p}\rangle = \langle \mathbf{G}, \sigma^{\otimes p}\rangle$ identically for every $\sigma \in \mathbb{R}^N$).

**Definition (Spiked tensor model and MLE objective).**

1. (Observation model.) The *symmetric rank-one spiked Gaussian $p$-tensor* observation (in the Ben Arous–Mei–Montanari–Nica normalization) is

$$
\mathbf{Y} := \lambda\, u^{\otimes p} + \frac{1}{\sqrt{2 N}}\, \mathbf{W} \in (\mathbb{R}^N)^{\otimes p}.
$$

2. (Maximum-likelihood landscape.) Maximizing the Gaussian log-likelihood over the unit sphere $S^{N-1}(1)$ is equivalent to maximizing the random spherical polynomial

$$
f(\sigma) := \langle \mathbf{Y}, \sigma^{\otimes p} \rangle = \lambda\, \langle \sigma, u \rangle^p + \frac{1}{\sqrt{2 N}} \sum_{i_1, \dots, i_p = 1}^{N} G_{i_1 \dots i_p}\, \sigma_{i_1} \cdots \sigma_{i_p},
\qquad \sigma \in S^{N-1}(1).
$$

With $\sigma = \tilde{\sigma} / \sqrt{N}$ ($\tilde{\sigma} \in S^{N-1}(\sqrt{N})$), the noise term equals $(2)^{-1/2} N^{-1} H_{N, p}(\tilde{\sigma})$ and the deterministic signal equals $\lambda m^p$ where $m := \langle \sigma, u \rangle \in [-1, 1]$ is the signal correlation (overlap).

3. (Correlation- and energy-resolved critical counters.) For Borel sets $M \subset [-1, 1]$ and $E \subset \mathbb{R}$, define the counts of all critical points and of local maxima (index $N - 1$, i.e. $\nabla_{\mathbb{S}}^2 f(\sigma) \preceq 0$):

$$
\operatorname{Crt}_{N, \star}(M, E) := \sum_{\sigma :\, \nabla_{\mathbb{S}} f(\sigma) = 0} \mathbf{1}\{\langle \sigma, u \rangle \in M\}\, \mathbf{1}\{f(\sigma) \in E\},
$$

$$
\operatorname{Crt}_{N, 0}(M, E) := \sum_{\sigma :\, \nabla_{\mathbb{S}} f(\sigma) = 0} \mathbf{1}\{\langle \sigma, u \rangle \in M\}\, \mathbf{1}\{f(\sigma) \in E\}\, \mathbf{1}\bigl\{\nabla_{\mathbb{S}}^2 f(\sigma) \preceq 0\bigr\}.
$$

## Depends on

- [Pure spherical p-spin Hamiltonian and critical-point counters](pure-spherical-p-spin-hamiltonian.md): pure spherical $p$-spin Gaussian noise Hamiltonian $H_{N,p}$
- [Riemannian gradient and Hessian on the sphere](riemannian-gradient-and-hessian-on-the-sphere.md): Riemannian gradient and Hessian on $S^{N-1}(1)$

## Proof depends on

None.

## Background

- [Low-degree hardness of tensor principal component analysis](../../../Probability/statistical-estimation/minimax-lower-bounds/low-degree-likelihood-ratio-method/tensor-pca-low-degree-hardness.md): low-degree polynomial hardness of spiked tensor PCA below $\lambda \asymp N^{(p-2)/4}$

## Sources

- G. Ben Arous, S. Mei, A. Montanari, and M. Nica, "The Landscape of the Spiked Tensor Model", *Communications on Pure and Applied Mathematics* 72 (2019), 2282–2330, §§1–2, [doi:10.1002/cpa.21861](https://doi.org/10.1002/cpa.21861).
- E. Richard and A. Montanari, "A statistical model for tensor PCA", *Advances in Neural Information Processing Systems* 27 (2014), 2897–2905, [arXiv:1411.1076](https://doi.org/10.48550/arXiv.1411.1076).
