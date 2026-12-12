# Isotropic Gaussian random fields on the high-dimensional sphere

A mixed spherical spin-glass Hamiltonian is a smooth centered isotropic Gaussian field $H_N$ on the sphere $S^{N-1}(\sqrt{N})$ whose covariance depends solely on the normalized overlap $R(\sigma, \sigma') = \langle \sigma, \sigma'\rangle / N$ via a mixture polynomial $\xi$.

Let $N \ge 2$ be an integer, and let $S^{N-1}(\sqrt{N}) := \{\sigma \in \mathbb{R}^N : \|\sigma\|_2^2 = N\}$ be the $(N-1)$-dimensional sphere of radius $\sqrt{N}$ equipped with the induced Riemannian metric and surface area measure. For $\sigma, \sigma' \in S^{N-1}(\sqrt{N})$, define their *normalized overlap*

$$
R(\sigma, \sigma') := \frac{1}{N} \langle \sigma, \sigma' \rangle = \frac{1}{N} \sum_{i = 1}^{N} \sigma_i \sigma'_i \in [-1, 1].
$$

Let $\xi(t) = \sum_{p = 2}^{\infty} \gamma_p^2 t^p$ be a nonnegative power series with $\gamma_p \ge 0$, $\xi(1) > 0$, and radius of convergence strictly larger than $1$ (in particular, $\xi(1)$, $\xi'(1)$, and $\xi''(1)$ are finite and strictly positive).

**Definition.** The *mixed spherical spin-glass Hamiltonian* with mixture $\xi$ is the centered smooth Gaussian random field $H_N : S^{N-1}(\sqrt{N}) \to \mathbb{R}$ defined by

$$
H_N(\sigma) := \sum_{p = 2}^{\infty} \gamma_p\, H_{N, p}(\sigma),
\qquad
H_{N, p}(\sigma) := \frac{1}{N^{(p - 1)/2}} \sum_{i_1, \dots, i_p = 1}^{N} J_{i_1 \dots i_p}^{(p)}\, \sigma_{i_1} \cdots \sigma_{i_p},
$$

where $(J_{i_1 \dots i_p}^{(p)})_{p \ge 2,\, 1 \le i_1, \dots, i_p \le N}$ are independent standard Gaussian random variables $\mathcal{N}(0, 1)$. Equivalently, $H_N$ is the unique (in law) centered Gaussian random field on $S^{N-1}(\sqrt{N})$ with rotation-invariant (isotropic) covariance

$$
\mathbb{E}\bigl[H_N(\sigma)\, H_N(\sigma')\bigr] = N\, \xi\bigl(R(\sigma, \sigma')\bigr) \qquad \text{for all } \sigma, \sigma' \in S^{N-1}(\sqrt{N}).
$$

A mixture is called *pure* when $\xi(t) = t^p$ for a single integer $p \ge 2$, and *non-pure* when at least two distinct indices $p$ have $\gamma_p > 0$ (equivalently $\xi''(1)\xi(1) + \xi'(1)\xi(1) - \xi'(1)^2 > 0$).

## Depends on

None.

## Proof depends on

None.

## Background

- [Covariance function of the SK model](../sherrington-kirkpatrick-model/sk-covariance.md): overlap-dependent Gaussian covariance in the discrete Sherrington–Kirkpatrick model
- [Sherrington–Kirkpatrick Hamiltonian](../sherrington-kirkpatrick-model/hamiltonian.md): discrete Ising counterpart of Gaussian spin-glass Hamiltonians

## Sources

- A. Auffinger and G. Ben Arous, "Complexity of random smooth functions on the high-dimensional sphere", *The Annals of Probability* 41 (2013), 4214–4247, §1, [doi:10.1214/13-AOP862](https://doi.org/10.1214/13-AOP862).
- A. Auffinger, G. Ben Arous, and J. Černý, "Random Matrices and Complexity of Spin Glasses", *Communications on Pure and Applied Mathematics* 66 (2013), 165–201, §1, [doi:10.1002/cpa.21422](https://doi.org/10.1002/cpa.21422).
