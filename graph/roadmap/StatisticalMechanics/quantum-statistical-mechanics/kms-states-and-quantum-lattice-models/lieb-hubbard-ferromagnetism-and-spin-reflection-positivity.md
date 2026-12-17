# Lieb's theorems for the Hubbard model via spin-reflection positivity

Using reflection positivity in spin space, Lieb proved that the attractive Hubbard model has a unique spin-singlet ground state at every even filling, and the repulsive half-filled Hubbard model on a connected bipartite lattice has unique total spin $S = \frac{1}{2}||A| - |B||$.

Let $G = (V, E)$ be a finite connected graph with real symmetric hopping amplitudes $t_{xy} = t_{yx} \in \mathbb{R}$ ($t_{xy} \neq 0$ for $\{x, y\} \in E$), and let $H_V^{\mathrm{Hub}}$ be the Fermi–Hubbard Hamiltonian with uniform on-site coupling $U \in \mathbb{R}$ and total spin operator $\mathbf{S}_{\mathrm{tot}} = \sum_{x \in V} \mathbf{S}_x$, where $\mathbf{S}_x = \tfrac12 \sum_{\sigma, \sigma'} c^\dagger_{x\sigma} \boldsymbol{\sigma}_{\sigma\sigma'} c_{x\sigma'}$ is the fermionic spin at $x$ ($\boldsymbol\sigma$ the vector of Pauli matrices) (with total spin quantum number $S$ defined by $\mathbf{S}_{\mathrm{tot}}^2 = S(S+1)$).

**Theorem (Lieb, 1989).**

1. (Attractive Hubbard model, $U < 0$.) On any finite connected graph $G = (V, E)$ and for every even electron number $N = 2M$ with $0 \le N \le 2|V|$, the ground state of $H_V^{\mathrm{Hub}}$ in the $N$-electron sector is unique and is a spin singlet ($S = 0$).

2. (Repulsive half-filled Hubbard model on bipartite lattices, $U > 0$.) Suppose $G = (A \sqcup B, E)$ is connected and bipartite (every edge joins a vertex of $A$ to a vertex of $B$). At half-filling $N = |V|$, the ground state of $H_V^{\mathrm{Hub}}$ is unique up to the $(2S + 1)$-fold $SU(2)$ spin degeneracy, and its total spin is

$$
S = \frac{1}{2} \big| |A| - |B| \big|.
$$

In particular, on a balanced bipartite lattice ($|A| = |B|$) the half-filled ground state is a unique singlet ($S = 0$), whereas on an imbalanced bipartite lattice (such as the Lieb lattice with $|A| - |B| = c |V| > 0$), the ground state exhibits rigorous ferrimagnetism with macroscopic total spin proportional to $|V|$.

## Depends on

- [Quantum Heisenberg and Fermi–Hubbard lattice Hamiltonians](quantum-spin-and-hubbard-lattice-hamiltonians.md): Fermi–Hubbard lattice Hamiltonian $H_V^{\mathrm{Hub}}$

## Proof depends on

- [Quantum Heisenberg and Fermi–Hubbard lattice Hamiltonians](quantum-spin-and-hubbard-lattice-hamiltonians.md): particle–hole transformation on the $B$-sublattice mapping $U > 0$ to $U < 0$
- [Quantum reflection positivity and Gaussian domination](quantum-reflection-positivity-and-gaussian-domination.md): spin-space reflection positivity between $\uparrow$ and $\downarrow$ Fock factors

## Expansion

Expand into: (1) matrix representation of $S_{\mathrm{tot}}^z = 0$ states in $\mathcal{F}_\uparrow \otimes \mathcal{F}_\downarrow$ as operators $W \in \mathcal{B}(\mathcal{F}_\uparrow)$; (2) spin-reflection positivity showing the ground-state operator $W$ for $U < 0$ can be chosen positive semidefinite ($W \ge 0$); (3) connectedness / Perron–Frobenius argument proving strict positivity $W > 0$ and hence uniqueness and $S = 0$; (4) bipartite Shiba particle–hole transformation $c_{x,\downarrow} \mapsto (-1)^{x \in B} c_{x,\downarrow}^\dagger$ transferring the $U < 0$ theorem to $U > 0$ at half-filling and fixing $S = \frac{1}{2}||A| - |B||$.

## Sources

- E. H. Lieb, "Two theorems on the Hubbard model", *Physical Review Letters* 62 (1989), 1201–1204, Theorems 1 and 2, [doi:10.1103/PhysRevLett.62.1201](https://doi.org/10.1103/PhysRevLett.62.1201).
- H. Tasaki, *Physics and Mathematics of Quantum Many-Body Systems*, Springer, 2020, Chapter 10, Theorem 10.3, [doi:10.1007/978-3-030-41265-4](https://doi.org/10.1007/978-3-030-41265-4).
