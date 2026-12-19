# Troyer–Wiese NP-hardness of curing the generic QMC sign problem

A polynomial-complexity solution of the generic QMC sign problem in Troyer and Wiese's sense would decide the NP-complete three-dimensional $\pm J$ Ising spin-glass ground-state problem in randomized polynomial time, implying $\mathrm{NP} \subseteq \mathrm{BPP}$.

Consider the three-dimensional lattice quantum spin glass $H_{\mathrm{SG}}^X := -\sum_{\langle i, j \rangle} J_{ij} X_i X_j$ with nearest-neighbor couplings $J_{ij} \in \{0, -1, +1\}$ (which is unitarily equivalent by $W^{\otimes N}$ to the classical three-dimensional $\pm J$ Ising spin glass $H_{\mathrm{SG}} = -\sum_{\langle i, j \rangle} J_{ij} Z_i Z_j$).

In the computational $Z$-basis, the QMC representation of $H_{\mathrm{SG}}^X$ exhibits a sign problem, while its associated bosonic reference model (with ferromagnetic couplings $|J_{ij}|$) is sign-free and admits polynomial-time cluster QMC algorithms. At inverse temperature $\beta \ge N \ln 2 + \ln(12 N)$ (setting unit coupling scale $J = 1$), the thermal average energy $\langle H_{\mathrm{SG}}^X \rangle_\beta$ is strictly below $E_* + 1/2$ if some spin configuration has energy at most $E_*$, and strictly above $E_* + 1$ otherwise. Hence a solution of the sign problem in Troyer and Wiese's sense (an algorithm of polynomial complexity for the thermal average energy of a system whose bosonic reference version has one) would decide the NP-complete three-dimensional $\pm J$ Ising spin-glass ground-state problem in randomized polynomial time, so that $\mathrm{NP} \subseteq \mathrm{BPP}$; in Troyer and Wiese's terminology, the generic sign problem is NP-hard.

## Depends on

- [Exponential variance and sample-complexity blow-up from the sign problem](sign-problem-exponential-variance-blow-up.md)
- [3D ISING SPIN GLASS GROUND STATE is NP-complete](../../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/maximum-cut-on-restricted-graph-classes/3d-ising-spin-glass-ground-state/3d-ising-spin-glass-ground-state-is-np-c.md)

## Proof depends on

- [Exponential variance and sample-complexity blow-up from the sign problem](sign-problem-exponential-variance-blow-up.md)
- [3D ISING SPIN GLASS GROUND STATE is NP-complete](../../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/maximum-cut-on-restricted-graph-classes/3d-ising-spin-glass-ground-state/3d-ising-spin-glass-ground-state-is-np-c.md)

## Expansion

Decompose into: (a) unitary equivalence of the classical 3D $\pm J$ Ising spin glass $H_{\mathrm{SG}}$ and the non-stoquastic computational-basis Hamiltonian $H_{\mathrm{SG}}^X$; (b) the finite-temperature separation of Troyer and Wiese: at $\beta \ge N \ln 2 + \ln(12N)$ the thermal average energy is below $E_* + 1/2$ or above $E_* + 1$; (c) polynomial-time cluster QMC solvability of the ferromagnetic bosonic reference model; and (d) the $\mathrm{NP} \subseteq \mathrm{BPP}$ consequence from a polynomial-complexity solution of the sign problem (Troyer and Wiese, footnote 9).

## Sources

- M. Troyer and U.-J. Wiese, *Computational complexity and fundamental limitations to fermionic quantum Monte Carlo simulations*, Physical Review Letters 94(17) (2005), 170201, [DOI:10.1103/PhysRevLett.94.170201](https://doi.org/10.1103/PhysRevLett.94.170201), [arXiv:cond-mat/0408370](https://arxiv.org/abs/cond-mat/0408370).
- F. Barahona, *On the computational complexity of Ising spin glass models*, Journal of Physics A: Mathematical and General 15(10) (1982), 3241–3253, [DOI:10.1088/0305-4470/15/10/028](https://doi.org/10.1088/0305-4470/15/10/028).
