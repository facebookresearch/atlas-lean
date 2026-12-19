# Hastings 1D area law for gapped local Hamiltonians

Every unique ground state $|\Omega\rangle$ of a one-dimensional nearest-neighbor Hamiltonian $H = \sum_{i=1}^{N-1} h_{i, i+1}$ with local Hilbert-space dimension $d \ge 2$, bounded interaction norms $\|h_{i, i+1}\| \le J$, and spectral gap $\gamma > 0$ obeys an area law: the entanglement entropy $S(\rho_A)$ across any contiguous cut is bounded by a constant $S_{\max}(d, J, \gamma)$ independent of chain length $N$.

Let $\mathcal{H} = (\mathbb{C}^d)^{\otimes N}$ ($N \ge 2$, $d \ge 2$) be a one-dimensional spin chain with nearest-neighbor Hermitian Hamiltonian

$$
H = \sum_{i=1}^{N-1} h_{i, i+1}, \qquad \|h_{i, i+1}\| \le J,
$$

having a unique ground state $|\Omega\rangle$ separated from the rest of the spectrum by a spectral gap $\gamma > 0$. For any contiguous bipartition $A = \{1, \dots, k\}$ and $B = \{k+1, \dots, N\}$ ($1 \le k \le N - 1$) with reduced density matrix $\rho_A = \operatorname{Tr}_B(|\Omega\rangle\langle\Omega|)$, Hastings (2007) proved that there exists a constant $S_{\max}(d, J, \gamma) < \infty$ independent of $N$ and $k$ such that

$$
S(\rho_A) \le S_{\max}(d, J, \gamma)
$$

(with Hastings's original bound scaling as $O(\exp(O((J/\gamma)\log d)))$, improved to polynomial in $J/\gamma$ and $\log d$ for frustration-free chains by Arad–Landau–Vazirani 2012). By contrast, Haar-random pure states on $(\mathbb{C}^d)^{\otimes N}$ obey a volume law with average entanglement entropy $\Theta(\min(k, N-k)\log_2 d)$ (Page 1993).

## Expansion

- Define, for $1 \le a \le b \le N$, $\rho_{a,b}$ as the reduced density matrix of the ground state on the sites $a, \dots, b$: $\rho_{a,b} = \operatorname{Tr}_{\{1, \dots, N\} \setminus \{a, \dots, b\}}\, |\Omega\rangle\langle\Omega|$ (Hastings, 2018, arXiv:0705.2024v4, p. 1).
- Prove that, with $v$ and $\xi_C$ the velocity and decay constant of the Lieb–Robinson bound, $\xi = \max(2v/\gamma, \xi_C)$ and $\xi' = 6\xi$, for every cut $j$ and every $l$ there are Hermitian, positive definite operators $O_B$, $O_L$, $O_R$ of norm at most $1$, with $O_L$ supported on sites $1, \dots, j$, $O_R$ on sites $j+1, \dots, N$ and $O_B$ on sites $j-l+1, \dots, j+l$, such that $\|O_B O_L O_R - P_0\| \le C_1(\xi)\, e^{-l/\xi'}$, where $P_0 = |\Omega\rangle\langle\Omega|$ and $C_1$ is bounded by a polynomial in $\xi$ (stated without proof in Hastings, 2018, arXiv:0705.2024v4, Lemma 1, equation (13), p. 3).
- Prove that if $\sigma$ is a mixture of pure states of Schmidt rank at most $k$ across the cut $j$ (a unit-trace density matrix $\sigma = \sum_\gamma P(\gamma)\,|\psi_\gamma\rangle\langle\psi_\gamma|$ in which each $\psi_\gamma = \sum_{\alpha=1}^{k} A(\alpha, \gamma)\,\Psi_L(\alpha, \gamma) \otimes \Psi_R(\alpha, \gamma)$ with $\Psi_L(\alpha, \gamma)$ a state on sites $1, \dots, j$ and $\Psi_R(\alpha, \gamma)$ a state on sites $j+1, \dots, N$) and $\langle\Omega, \sigma\,\Omega\rangle = P > 0$, then the ground state's entanglement entropy across the cut satisfies $S(\rho_{1,j}) \le \ln k + \xi' \ln(2C_1(\xi)^2/P) \ln d + F(\xi', d)$ with $F(\xi', d) = (\xi' + 4)\ln d + 1 + \ln(d^2 - 1) + \ln(\xi'/2 + 1)$ (stated without proof in Hastings, 2018, arXiv:0705.2024v4, Lemma 2, equations (14)–(16), pp. 3–4).
- Prove that if $S(\rho_{1,k}) \ge S_{\mathrm{cut}}$ for every cut $k = i, \dots, i + l_0$ and $l_0 \le (S_{\mathrm{cut}} - F(\xi', d))/\ln d - \xi'\ln C_1(\xi)$, then every interval $\{j-l+1, \dots, j+l\} \subseteq \{i, \dots, i+l_0\}$ satisfies $S(\rho_{j-l+1,j}) + S(\rho_{j+1,j+l}) - S(\rho_{j-l+1,j+l}) \ge (1 - 2\epsilon(l))\ln(1/\epsilon(l)) - C_2$, with $\epsilon(l) = C_1(\xi)e^{-l/\xi'}$ and a numerical constant $C_2$ (stated without proof in Hastings, 2018, arXiv:0705.2024v4, proof of the Main Theorem, equations (22)–(26), p. 4).
- Prove that, under the hypotheses of the previous step, with $S_l$ the maximum of $S(\rho_{j+1,j+l})$ over intervals $\{j+1, \dots, j+l\} \subseteq \{i, \dots, i+l_0\}$, iterating that bound from $l = \xi_0$, where $\xi_0 = \xi'^2\ln(2C_1(\xi))$, gives $S_l \le l \ln d - l\lfloor\log_2(l/\xi_0)\rfloor/\xi' + (2 + \ln C_1(\xi) + C_2)\,l/\xi_0$ for $\xi_0 < l \le l_0$ (Hastings, 2018, arXiv:0705.2024v4, proof of the Main Theorem, equations (9)–(10), p. 2).
- Prove that if $S(\rho_{1,k}) \ge S_{\mathrm{cut}}$ for every cut $k = i, \dots, i + l_0$ and $l_0 \le (S_{\mathrm{cut}} - F(\xi', d))/\ln d - \xi'\ln C_1(\xi)$, then $l_0 \le \xi'\ln(2C_1(\xi))\,2^{\lceil \xi'\ln d + (2 + C_2)\xi'/\xi_0 + 1/2\rceil}$ (stated without proof in Hastings, 2018, arXiv:0705.2024v4, proof of the Main Theorem, equation (11), p. 2).

This is an umbrella landmark frontier theorem. A complete expansion adds pages for:

- Hastings's spectral-projection operator decomposition across the boundary cut using the Gaussian-filtered Fourier representation of $P_0$ and the Lieb–Robinson light-cone approximation to approximate the ground-state projector by an operator product $O_B O_L O_R$ (Hastings, Lemma 1, Eq. (13)), where $O_L$ and $O_R$ act on the left and right of the cut and the boundary operator $O_B$ acts on both sides, its support overlapping the other two, with the lemma's error bound.
- Entropy-bound extraction showing that $S(\rho_A)$ is bounded by the buffer capacity $2\ell \log_2 d$ plus the tail contribution from the exponentially small Schmidt weights.
- Reduction of general (frustrated) 1D Hamiltonians to the AGSP framework via truncated local Hamiltonians and Chebyshev polynomials of the effective boundary Hamiltonian (Arad–Landau–Vazirani–Vidick 2017).

## Depends on

- [Finite-range and exponentially decaying quantum lattice spin systems](finite-range-quantum-lattice-spin-system.md)
- [Qudit local Hamiltonians, frustration-freeness and spectral gap](qudit-frustration-free-hamiltonian-and-spectral-gap.md)
- [Von Neumann entropy and Holevo information](../../quantum-shannon-theory/classical-quantum-information/von-neumann-entropy-and-holevo-information.md)

## Proof depends on

- [Lieb–Robinson velocity bound for quantum spin systems](lieb-robinson-velocity-bound.md)
- [Light-cone approximation of Heisenberg time evolution](light-cone-approximation-of-heisenberg-evolution.md)
- [Approximate ground-state projector (AGSP) entanglement bound](approximate-ground-state-projector-and-entanglement-reduction.md)

## Sources

- M. B. Hastings, *An area law for one-dimensional quantum systems*, J. Stat. Mech.: Theory Exp. 2007 (2007), issue 8, Main Theorem; arXiv:0705.2024v4. <https://arxiv.org/abs/0705.2024v4>
- I. Arad, Z. Landau and U. Vazirani, *Improved one-dimensional area law for frustration-free systems*, Phys. Rev. B 85 (2012), 195145, Section I. <https://doi.org/10.1103/PhysRevB.85.195145>
- I. Arad, Z. Landau, U. Vazirani and T. Vidick, *Rigorous RG algorithms and area laws for low energy eigenstates in 1D*, Commun. Math. Phys. 356 (2017), 65–105, Section 1. <https://doi.org/10.1007/s00220-017-2973-z>
- D. N. Page, *Average entropy of a subsystem*, Phys. Rev. Lett. 71 (1993), 1291–1294, equation (4). <https://doi.org/10.1103/PhysRevLett.71.1291>
- arXiv:0705.2024v4 (2018), read; published as M. B. Hastings, J. Stat. Mech.: Theory Exp. 2007 (2007), issue 8.
