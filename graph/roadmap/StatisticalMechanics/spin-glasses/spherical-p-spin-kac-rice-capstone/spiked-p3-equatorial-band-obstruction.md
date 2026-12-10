# Equatorial vanishing obstruction for degree-p rank-one spikes (p >= 3)

A homogeneous degree-$p$ rank-one spike $\lambda \langle \sigma, u\rangle^p$ ($p \ge 3$) vanishes, together with its spherical gradient and Hessian, everywhere on the equator $\langle \sigma, u\rangle = 0$.

Consider the spiked spherical $p$-spin landscape $f(\sigma) = \lambda \langle \sigma, u\rangle^p + (2N)^{-1/2} \langle \mathbf{W}, \sigma^{\otimes p}\rangle$ on $S^{N-1}(1)$ for any integer $p \ge 3$ and any fixed $N$-independent signal-to-noise ratio $\lambda > 0$.

**Theorem (Ben Arous–Mei–Montanari–Nica, 2019, §1).**

1. (Vanishing derivatives on the equator.) Let $s(\sigma) := \lambda \langle \sigma, u\rangle^p$ on $S^{N-1}(1)$, and let $m = \langle \sigma, u\rangle$. At every point $\sigma$ on the equator $\mathcal{E} := \{\sigma \in S^{N-1}(1) : \langle \sigma, u\rangle = 0\}$, because $p \ge 3$ implies $p - 1 \ge 2$ and $p - 2 \ge 1$:

$$
s(\sigma) = \lambda m^p\big|_{m = 0} = 0,
\qquad
\nabla_{\mathbb{S}} s(\sigma) = \lambda p m^{p - 1} P_\sigma u\big|_{m = 0} = 0,
\qquad
\nabla_{\mathbb{S}}^2 s(\sigma) = \lambda p(p - 1) m^{p - 2} P_\sigma u u^\top P_\sigma - p \lambda m^p I_{N - 1}\big|_{m = 0} = 0.
$$

## Depends on

- [Riemannian gradient and Hessian on the sphere](../kac-rice-and-random-landscapes/riemannian-gradient-and-hessian-on-the-sphere.md): spherical gradient and Hessian of homogeneous degree-$p$ functions

## Sources

- G. Ben Arous, S. Mei, A. Montanari, and M. Nica, "The Landscape of the Spiked Tensor Model", *Communications on Pure and Applied Mathematics* 72 (2019), 2282–2330, §1, [doi:10.1002/cpa.21861](https://doi.org/10.1002/cpa.21861).
