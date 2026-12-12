# Schuch–Verstraete: interacting electrons and the hardness of the universal density functional

Schuch and Verstraete proved that estimating the ground energy of the two-dimensional Hubbard model at half filling, with strong on-site repulsion and site-dependent magnetic fields, is QMA-complete, and deduced that evaluating the universal functional of density functional theory is QMA-hard under Turing reductions.

**Theorem (Schuch–Verstraete, 2009).** (a) *Hubbard model.* On an $L \times L$ square lattice with $N = L^2$ sites, let

$$
H_{\mathrm{Hubb}} = -t \sum_{\langle i,j \rangle, s} a_{i,s}^\dagger a_{j,s} + U \sum_i n_{i\uparrow} n_{i\downarrow} - \sum_i \vec\sigma_i \cdot \vec B_i,
$$

with $s \in \{\uparrow, \downarrow\}$, $\langle i,j \rangle$ running over ordered nearest-neighbour pairs, $n_{i s} = a_{i s}^\dagger a_{i s}$, $\vec\sigma_i = \sum_{s,s'} \vec\sigma_{s s'} a_{i s}^\dagger a_{i s'}$ the spin density at site $i$, hopping $t > 0$, repulsion $U > 0$, and fields $\vec B_i \in \mathbb{R}^3$ given with $\mathrm{poly}(N)$ bits and magnitude $\mathrm{poly}(N)$. Restrict to the half-filled sector of exactly $N$ electrons. Given $t, U, (\vec B_i)$ and thresholds $a < b$ with $b - a \ge 1/\mathrm{poly}(N)$, deciding whether the ground energy in that sector is at most $a$ or at least $b$ is in $\mathrm{QMA}$, and it is $\mathrm{QMA}$-hard already for instances with $U/t$ growing polynomially in $N$ (the strong-coupling regime used by the reduction). (b) *Universal functional.* For electrons with the Hamiltonian $T + I + V$ (kinetic energy, a fixed pairwise repulsion, and an external potential $V$ consisting of an electrostatic field coupled to the charge density and a magnetic field coupled to the spin density), let $F[\rho] = \min_{\Omega \to \rho} \mathrm{tr}[(T + I)\Omega]$, minimized over $N$-electron density operators $\Omega$ with spin-resolved one-electron density $\rho$. For the lattice potentials realizing (a), the relevant densities have the form $\rho(r) = \sum_{i,s,s'} \lambda_{i,s,s'} |w_i(r)|^2 |s\rangle\langle s'|$ with explicit mode functions $w_i$ and parameters $\lambda \in \mathbb{R}^{4N}$, and the ground energy equals $\min_\rho \{\mathrm{tr}(V\rho) + F[\rho]\}$, a convex minimization over this set. Hence a classical polynomial-time algorithm with an oracle evaluating $F$ to inverse-polynomial accuracy on such densities decides the problem in (a): $\mathrm{QMA} \subseteq \mathrm{P}^{F}$, that is, evaluating $F$ is $\mathrm{QMA}$-hard under polynomial-time Turing reductions.

## Expansion

Membership in (a) follows from the Jordan–Wigner transform: the ground state, written on qubits, is a witness whose energy can be estimated efficiently. Hardness proceeds through a chain of perturbative gadgets starting from the $\mathrm{QMA}$-complete Pauli-interaction Hamiltonian on a two-dimensional lattice (Oliveira–Terhal): mediator-qubit gadgets with strong local fields reduce arbitrary Pauli couplings successively to Ising, $XX + YY$ and Heisenberg couplings, and an erasure gadget embeds the resulting sparse lattice into the full square lattice, giving $\mathrm{QMA}$-completeness of the 2D Heisenberg antiferromagnet with local fields. At half filling with $U \gg t$, second-order perturbation theory gives the effective Heisenberg coupling $J = t^2/U$ with error $O(N^3 t^3/U^2)$, so $U/t$ must grow polynomially. Vanishing couplings would leave independent one-site terms, which is why the regime is part of the statement. For (b), the Hubbard model arises from the continuum Hamiltonian for a suitable lattice potential, and convexity of $F$ over the convex set of admissible $\lambda$ lets an ellipsoid-type method minimize $\mathrm{tr}(V\rho) + F[\rho]$ to polynomial accuracy with an $F$-oracle. The source also remarks that for the non-convex pure-state definition of $F$, efficient certification of $F$ would give classical certificates for the ground energy.

Key unstated prerequisites needed before this node is ready for formalization:

- The Hubbard model in second quantization, the half-filled sector, and the strong-coupling (Schrieffer–Wolff) effective Heisenberg Hamiltonian with error bounds.
- Perturbative gadgets for Pauli, Ising, $XX + YY$ and Heisenberg couplings, and QMA-completeness of the 2D Heisenberg model with local fields.
- The Levy–Lieb constrained-search universal functional on spin-resolved densities, its convexity, and minimization of convex functions with an approximate evaluation oracle.

## Depends on

- [The 2-local Hamiltonian problem is QMA-complete](../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/local-hamiltonian-qma-complete.md)

## Proof depends on

- [The 2-local Hamiltonian problem is QMA-complete](../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/local-hamiltonian-qma-complete.md)
- [Oliveira–Terhal: 2-local qubit Hamiltonians on the square lattice are QMA-complete](oliveira-terhal-2d-lattice-qma.md)

## Sources

- N. Schuch and F. Verstraete, “Computational complexity of interacting electrons and fundamental limitations of density functional theory”, *Nature Physics* 5(10) (2009), 732–735, [doi:10.1038/nphys1370](https://doi.org/10.1038/nphys1370) (main text: Eq. (4) for the Hubbard model with local fields, the gadget chain to the Heisenberg model Eq. (6), the half-filled strong-coupling reduction, and the DFT consequence via Eqs. (2)–(3); details in the Supplementary Material).
