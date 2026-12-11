# Thermal excitation and cavity dephasing in stabilized cat qubits

For a driven-dissipative cat qubit under single-photon loss $\kappa_1 \mathcal{D}[a]$ and cavity dephasing $\kappa_\phi \mathcal{D}[a^\dagger a]$ below the confinement rate, bit-flip errors scale as $|\alpha|^2 e^{-c|\alpha|^2}\kappa_{\mathrm{err}}$ ($2 \le c \le 4$ for loss, $c = 2$ for dephasing), while dephasing acts mainly as shifted-Fock heating without inducing phase flips.

**(Chamberland et al. 2022, Section II, Eqs. (4)–(6), and Appendix D.)** For $\dot{\rho} = \kappa_2 \mathcal{D}[a^2 - \alpha^2]\rho + \kappa_1 \mathcal{D}[a]\rho + \kappa_\phi \mathcal{D}[a^\dagger a]\rho$ with the confinement rate above the error rate ($\kappa_{\mathrm{err}} = \kappa_1$ for loss, $\kappa_\phi$ for dephasing), the bit-flip rate scales as $|\alpha|^2 e^{-c|\alpha|^2} \kappa_{\mathrm{err}}$, with $2 \le c \le 4$ for loss and $c = 2$ for dephasing, while the phase-flip rate increases linearly as $|\alpha|^2 \kappa_{\mathrm{err}}$. For an idling stabilized cat, dephasing acts mainly as heating $\kappa_\phi \alpha^2 \mathcal{D}[\hat{I} \otimes \hat{b}^\dagger]$ in the shifted Fock basis, which induces no phase flips.

## Depends on

- [Exponential bit-flip suppression and noise bias in stabilized cat qubits](exponential-bit-flip-suppression-in-stabilized-cat-qubits.md)
- [Bosonic single-photon loss and two-photon dissipation Lindbladian](../../../quantum-operations/open-quantum-systems-and-lindblad-dynamics/bosonic-photon-loss-and-two-photon-dissipation-lindbladian.md)

## Proof depends on

- [Exponential bit-flip suppression and noise bias in stabilized cat qubits](exponential-bit-flip-suppression-in-stabilized-cat-qubits.md)
- [Second-order adiabatic elimination for open quantum systems](../../../quantum-operations/open-quantum-systems-and-lindblad-dynamics/adiabatic-elimination-for-open-quantum-systems.md)

## Sources

- C. Chamberland et al., *Building a Fault-Tolerant Quantum Computer Using Concatenated Cat Codes*, PRX Quantum 3 (2022), 010329, Section II, Eqs. (4)–(6), and Appendix D. [https://doi.org/10.1103/PRXQuantum.3.010329](https://doi.org/10.1103/PRXQuantum.3.010329)
- R. Lescanne et al., *Exponential suppression of bit-flips in a qubit encoded in an oscillator*, Nat. Phys. 16 (2020), 509–513. [https://doi.org/10.1038/s41567-020-0824-x](https://doi.org/10.1038/s41567-020-0824-x)
