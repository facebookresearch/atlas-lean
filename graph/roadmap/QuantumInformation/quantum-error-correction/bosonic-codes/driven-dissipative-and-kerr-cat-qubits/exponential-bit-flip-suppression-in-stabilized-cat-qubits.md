# Exponential bit-flip suppression and noise bias in stabilized cat qubits

In a stabilized cat qubit of amplitude $|\alpha| > 0$, coherent-state overlap $e^{-2|\alpha|^2}$ suppresses bit flips between $|0_L\rangle \approx |\alpha\rangle$ and $|1_L\rangle \approx |-\alpha\rangle$ exponentially in $|\alpha|^2$; in driven-dissipative cats under weak loss or dephasing, bit-flip rates scale as $e^{-c|\alpha|^2}$ and noise bias grows exponentially.

Let $\alpha > 0$ be real, let $\mathcal{C}_\alpha = \operatorname{span}\{|\mathcal{C}_\alpha^+\rangle, |\mathcal{C}_\alpha^-\rangle\}$ be stabilized by $\mathcal{L}_2 = \kappa_2 \mathcal{D}[a^2 - \alpha^2]$ ($\kappa_2 > 0$) or by the Kerr-cat Hamiltonian $H_K = -K(a^{\dagger 2} - \alpha^2)(a^2 - \alpha^2)$ ($K > 0$), and define the logical computational basis $|0_L\rangle = (|\mathcal{C}_\alpha^+\rangle + |\mathcal{C}_\alpha^-\rangle)/\sqrt{2}$, $|1_L\rangle = (|\mathcal{C}_\alpha^+\rangle - |\mathcal{C}_\alpha^-\rangle)/\sqrt{2}$.

**(Theorem, Mirrahimi et al. 2014; Lescanne et al. 2020; Chamberland et al. 2022, Section II.A, Eqs. (2)–(5).)**

**(1) Coherent-state localization.** $|0_L\rangle = |\alpha\rangle + O(e^{-2\alpha^2})$ and $|1_L\rangle = |-\alpha\rangle + O(e^{-2\alpha^2})$, while $|\langle\alpha|-\alpha\rangle| = e^{-2\alpha^2}$ (Lescanne et al. 2020; Chamberland et al. 2022, Eqs. (2)–(3)).

**(2) Exponential bit-flip suppression in driven-dissipative cats.** For a driven-dissipative cat qubit ($\mathcal{L}_2 = \kappa_2 \mathcal{D}[a^2 - \alpha^2]$) subject to weak single-photon loss $\kappa_1 \mathcal{D}[a]$ or pure dephasing $\kappa_\phi \mathcal{D}[a^\dagger a]$ with error rate below the confinement rate, bit flips between $|0_L\rangle$ and $|1_L\rangle$ are exponentially suppressed in $|\alpha|^2$, scaling as $e^{-c|\alpha|^2}$ up to a prefactor, with $2 \le c \le 4$ for single-photon loss and $c = 2$ for dephasing (Chamberland et al. 2022, Section II.A, Eq. (5)). Experimentally on a two-photon-dissipative cat qubit, Lescanne et al. (2020, Fig. 3) observe the bit-flip time increasing by a factor of $4.2$ per added photon up to $|\alpha|^2 \approx 3.5$. (In Kerr-cat qubits, phase-space localization in the double-well metapotential likewise suppresses bit-flip transitions exponentially in $|\alpha|^2$ for local perturbations weaker than the gap $4K|\alpha|^2$, Puri et al. 2020; Grimm et al. 2020, with model-dependent exponents.)

**(3) Exponential noise bias.** Combining the leading linear phase-flip scaling under single-photon loss with exponential bit-flip suppression yields a noise bias $\eta = p_Z / p_X$ that grows exponentially with the mean photon number $|\alpha|^2$.

## Depends on

- [Single-photon loss action and linear phase-flip rate on cat qubits](single-photon-loss-action-and-linear-phase-flip-rate.md)
- [Steady-state Bloch-ball manifold and conserved invariants of two-photon dissipation](steady-state-bloch-sphere-manifold-and-conserved-invariants.md)
- [Kerr-cat displaced-frame Hamiltonian and large-amplitude energy gap](kerr-cat-displaced-frame-energy-gap.md)

## Proof depends on

- [Single-photon loss action and linear phase-flip rate on cat qubits](single-photon-loss-action-and-linear-phase-flip-rate.md)
- [Steady-state Bloch-ball manifold and conserved invariants of two-photon dissipation](steady-state-bloch-sphere-manifold-and-conserved-invariants.md)
- [Overlap modulus of Fock-space coherent states](../../../../Analysis/complex-analysis/analytic-function-spaces/fock-space/norm-inner-fock-coherent-fock-coherent.md)

## Sources

- M. Mirrahimi et al., *Dynamically protected cat-qubits: a new paradigm for universal quantum computation*, New J. Phys. 16 (2014), 045014, Section 2. [https://doi.org/10.1088/1367-2630/16/4/045014](https://doi.org/10.1088/1367-2630/16/4/045014)
- R. Lescanne et al., *Exponential suppression of bit-flips in a qubit encoded in an oscillator*, Nat. Phys. 16 (2020), 509–513 (`arXiv:1907.11729`), Fig. 3. [https://doi.org/10.1038/s41567-020-0824-x](https://doi.org/10.1038/s41567-020-0824-x), [https://arxiv.org/abs/1907.11729](https://arxiv.org/abs/1907.11729)
- C. Chamberland et al., *Building a Fault-Tolerant Quantum Computer Using Concatenated Cat Codes*, PRX Quantum 3 (2022), 010329 (`arXiv:2012.04108`), Section II.A, Eqs. (2)–(5). [https://doi.org/10.1103/PRXQuantum.3.010329](https://doi.org/10.1103/PRXQuantum.3.010329), [https://arxiv.org/abs/2012.04108](https://arxiv.org/abs/2012.04108)
