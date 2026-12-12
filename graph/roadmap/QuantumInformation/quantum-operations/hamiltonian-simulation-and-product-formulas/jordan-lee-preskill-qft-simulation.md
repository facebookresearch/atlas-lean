# Jordan–Lee–Preskill: polynomial-time quantum simulation of scattering in $\phi^4$ theory

Jordan, Lee and Preskill gave a quantum algorithm that samples outcomes of particle scattering in massive lattice-regulated $\phi^4$ theory in one, two or three spatial dimensions, with each outcome probability correct to within ε, using a number of gates polynomial in the number of particles, their energy and 1/ε.

**Theorem (Jordan–Lee–Preskill, 2012).** Fix the number of spatial dimensions $d \in \{1, 2, 3\}$, a positive physical mass $m$, and a renormalized coupling $\lambda$ in the weak-coupling regime analysed in the paper. The scattering problem is regulated as follows: the field lives on a periodic lattice $\Omega = a\mathbb{Z}^d_{\hat{L}}$ with spacing $a$ and $V = \hat{L}^d$ sites, the field value at each site is truncated and digitized; the input is a list of $n_{\mathrm{in}}$ incoming momenta with total energy $E$, realized as free-theory wave packets created by smeared creation operators with spatially localized profiles and mutual separations large compared with $1/m$; the output is a list of outgoing particle momenta, read out as occupation numbers of the lattice momentum modes (a finite set of outcomes, with momentum resolution fixed by the lattice). There is a quantum algorithm that, on each run, outputs one outcome, and the probability of every outcome differs from the corresponding physical scattering probability by at most $\varepsilon$; the lattice spacing, volume and field digitization are chosen as functions of $\varepsilon$ so that discretization, finite-volume, field-truncation, Trotter and diabatic errors are each controlled. Within the paper's error analysis, which estimates discretization errors by effective field theory and diabatic errors perturbatively, the number of gates is polynomial in $n_{\mathrm{in}}$, $E$ and $1/\varepsilon$; its $\varepsilon$-dependence is $(1/\varepsilon)^{1.5 + o(1)}$, $(1/\varepsilon)^{2.376 + o(1)}$ and $(1/\varepsilon)^{3.564 + o(1)}$ for $d = 1, 2, 3$, where $o(1)$ absorbs logarithmic factors and exponent contributions that vanish as the order of the Suzuki–Trotter formulas grows.

## Expansion

The algorithm (i) prepares the vacuum of the free lattice theory, a multivariate Gaussian wavefunction, approximately and to error included in $\varepsilon$ by the Kitaev–Webb method on the digitized field registers; (ii) excites the incoming wave packets one at a time with local operations, the errors from overlapping packets decaying exponentially in their separation measured in units of $1/m$; (iii) switches on the interaction adiabatically, with a schedule whose speed is controlled by the mass gap and which compensates for the different dynamical phases of the packets; (iv) evolves under the lattice Hamiltonian with Suzuki–Trotter product formulas; (v) switches the interaction off adiabatically; and (vi) measures occupation numbers of momentum modes by phase estimation. The discretization error is $O(a^2)$ in all three dimensions by the effective-field-theory analysis, so $a \sim \sqrt{\varepsilon}$; the volume and the number of qubits per site scale only logarithmically in $1/\varepsilon$; the dominant costs are the adiabatic preparation for $d = 1$ and the free-vacuum preparation for $d = 2, 3$. The strong-coupling regime near the phase transition is treated separately in the paper and is not part of this statement.

Key unstated prerequisites needed before this node is ready for formalization:

- Lattice $\phi^4$ theory, its digitized and truncated Hilbert space, and bounds on field-truncation errors.
- Effective-field-theory bounds on lattice discretization errors for scattering probabilities in the weak-coupling regime.
- Approximate preparation of multivariate Gaussian states, and adiabatic state preparation for wave packets with a gap bound for the lattice Hamiltonian.
- Product-formula simulation of local lattice Hamiltonians with explicit error bounds, and phase estimation for mode occupation numbers.

## Depends on

- [Finite-dimensional Hamiltonian simulation problem and query models](hamiltonian-simulation-problem.md)

## Proof depends on

- [Finite-dimensional Hamiltonian simulation problem and query models](hamiltonian-simulation-problem.md)
- [Higher-order product-formula commutator scaling](higher-order-product-formula-commutator-scaling.md)
- [Quantum phase estimation](../../../ComputerScience/quantum-algorithms/quantum-phase-estimation.md)

## Sources

- S. P. Jordan, K. S. M. Lee and J. Preskill, “Quantum Algorithms for Quantum Field Theories”, *Science* 336(6085) (2012), 1130–1133, [doi:10.1126/science.1217069](https://doi.org/10.1126/science.1217069) (main text, Eq. (1) for the weak-coupling gate counts; supplementary material, Section A.1 for the algorithm steps and Section A.2 for the precision criterion and error budget).
