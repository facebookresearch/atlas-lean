# Dyson–Lieb–Simon infrared bound and Néel order in the quantum Heisenberg antiferromagnet

For the quantum Heisenberg antiferromagnet on $\mathbb{Z}^d$ ($d \ge 3$), quantum reflection positivity yields an infrared bound on the Duhamel two-point function and proves long-range Néel order at low temperature for $S \ge 1$ in $d \ge 3$ and $S = 1/2$ in sufficiently high $d$.

Consider the nearest-neighbor spin-$S$ quantum Heisenberg antiferromagnet $H_L = \sum_{\{x, y\}} \mathbf{S}_x \cdot \mathbf{S}_y$ on the periodic hypercubic torus $\mathbb{T}_L^d$ of even side $L \ge 2$ ($d \ge 3$, $S \in \frac{1}{2}\mathbb{N}_{\ge 1}$), at inverse temperature $\beta > 0$. For $k \in \mathbb{T}_L^{*d}$, let $\hat{S}^3(k) = |\mathbb{T}_L^d|^{-1/2} \sum_x e^{-i k \cdot x} S_x^3$ and let $E(k) = \sum_{j=1}^d (1 - \cos k_j)$, with staggered momentum $\pi_d = (\pi, \dots, \pi)$. With $Z = \operatorname{tr} e^{-\beta H_L}$, the thermal expectation is $\langle A \rangle_\beta = \langle A \rangle_{\mathbb{T}_L^d; \beta} = Z^{-1} \operatorname{tr}(A e^{-\beta H_L})$, and the Duhamel two-point function (Dyson–Lieb–Simon, eq. (16)) is

$$
(X, Y)_\beta = Z^{-1} \int_0^1 \operatorname{tr}\big(e^{-s\beta H_L} X^* e^{-(1-s)\beta H_L} Y\big)\, ds.
$$

**Theorem (Dyson–Lieb–Simon, 1978).**

1. (Quantum infrared bound.) For every $k \in \mathbb{T}_L^{*d} \setminus \{\pi_d\}$, the Duhamel two-point function satisfies

$$
\big(\hat{S}^3(k),\, \hat{S}^3(k)\big)_{\beta} \le \frac{1}{2\beta\, E(k + \pi_d)}.
$$

2. (Falk–Bruch bound and Néel long-range order.) Combining the Duhamel infrared bound with the Falk–Bruch inequality relating $(\hat{S}^3(k), \hat{S}^3(k))_\beta$ to the static correlation $\langle \hat{S}^3(k)^* \hat{S}^3(k) \rangle_\beta$ and the double-commutator sum rule $c_k = \langle [\hat{S}^3(k)^*, [H_L, \hat{S}^3(k)]] \rangle_\beta$, the staggered long-range order parameter is strictly positive at sufficiently large $\beta$:

$$
\liminf_{L \to \infty} \frac{1}{|\mathbb{T}_L^d|^2} \sum_{x, y \in \mathbb{T}_L^d} (-1)^{\|x - y\|_1} \langle S_x^3 S_y^3 \rangle_{\mathbb{T}_L^d; \beta} > 0
$$

whenever $d \ge 3$ and $S \ge 1$, or $S = 1/2$ and $d$ is sufficiently large (and in $d = 3$, $S = 1/2$ in the ground state $T = 0$ by Kennedy–Lieb–Shastry).

## Depends on

- [Quantum Heisenberg and Fermi–Hubbard lattice Hamiltonians](quantum-spin-and-hubbard-lattice-hamiltonians.md): quantum Heisenberg lattice Hamiltonian
## Proof depends on

- [Quantum reflection positivity and Gaussian domination](quantum-reflection-positivity-and-gaussian-domination.md): Gaussian domination inequality for staggered spin gradients

## Background

- [Spontaneous magnetization of the quantum Heisenberg ferromagnet](../../gibbs-states-and-phase-transitions/low-temperature-heisenberg-ferromagnet.md): spontaneous magnetization of the quantum Heisenberg ferromagnet

## Expansion

Expand into: (1) sublattice $\pi$-rotation transforming the antiferromagnet into a reflection-positive interaction; (2) second-derivative extraction of the Duhamel infrared bound from Gaussian domination; (3) the Falk–Bruch inequality connecting Duhamel and thermal expectations via the double commutator $c_k$; (4) the $d$-dimensional momentum sum-rule integral inequality establishing positive Néel order for $S \ge 1$ ($d \ge 3$) and $S = 1/2$ (sufficiently large $d$).

## Sources

- F. J. Dyson, E. H. Lieb, and B. Simon, "Phase transitions in quantum spin systems with isotropic and nonisotropic interactions", *Journal of Statistical Physics* 18 (1978), 335–383, Theorem 6.1 (infrared bound) and the end of §6 (Néel order), [doi:10.1007/BF01106729](https://doi.org/10.1007/BF01106729).
- T. Kennedy, E. H. Lieb, and B. S. Shastry, "Existence of Néel order in some spin-$1/2$ Heisenberg antiferromagnets", *Journal of Statistical Physics* 53 (1988), 1019–1030, [doi:10.1007/BF01023854](https://doi.org/10.1007/BF01023854).
- H. Tasaki, *Physics and Mathematics of Quantum Many-Body Systems*, Springer, 2020, Chapter 4 (Long-Range Order and Spontaneous Symmetry Breaking in the Antiferromagnetic Heisenberg Model), [doi:10.1007/978-3-030-41265-4](https://doi.org/10.1007/978-3-030-41265-4).
