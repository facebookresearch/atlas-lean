# Cavity dephasing and single-photon loss in stabilized cat qubits

For an idling driven-dissipative cat qubit under loss $\kappa_1 \mathcal{D}[a]$ and dephasing $\kappa_\phi \mathcal{D}[a^\dagger a]$, bit-flip rates scale as $|\alpha|^2 e^{-c|\alpha|^2}\kappa_{\mathrm{err}}$ ($2 \le c \le 4$ for loss, $c = 2$ for dephasing), while loss drives the idle phase-flip rate $|\alpha|^2\kappa_1$ and pure dephasing acts as shifted-Fock heating without idle phase flips.

**(Chamberland et al. 2022, Section II.A, Eqs. (4)–(5), and Appendix D, Eq. (D37).)** Consider an idling driven-dissipative cat qubit governed by $\dot{\rho} = \kappa_2 \mathcal{D}[a^2 - \alpha^2](\rho) + \kappa_1 \mathcal{D}[a](\rho) + \kappa_\phi \mathcal{D}[a^\dagger a](\rho)$ ($\alpha > 0$) with error rates below the confinement rate.

**(1) Distinct effects of loss and pure dephasing during idling.** Single-photon loss $\kappa_1 \mathcal{D}[a]$ induces logical phase flips at the leading large-cat rate $|\alpha|^2 \kappa_1$ and exponentially suppressed bit flips scaling as $|\alpha|^2 e^{-c|\alpha|^2}\kappa_1$ ($2 \le c \le 4$). By contrast, pure cavity dephasing $\kappa_\phi \mathcal{D}[a^\dagger a]$ commutes with photon-number parity $\Pi = (-1)^{a^\dagger a}$, so during idling ($\kappa_1 = 0$) it induces **no** logical phase flips, while contributing exponentially suppressed bit flips scaling as $|\alpha|^2 e^{-2|\alpha|^2}\kappa_\phi$.

**(2) Shifted-Fock heating representation of idling dephasing.** Decompose the oscillator Hilbert space in the shifted Fock basis $\mathcal{H} \simeq \mathbb{C}^2 \otimes \ell^2(\mathbb{N})$ around the two coherent wells $|\pm\alpha\rangle$, where the annihilation operator acts at large $|\alpha|$ as $a \approx \bar{Z} \otimes (\hat{b} + \alpha)$ and $\hat{b}$ ($\hat{b}^\dagger$) is the shifted-mode annihilation (creation) operator exciting the gauge Fock states above each coherent well (Chamberland et al. 2022, Section III.A and Appendix D). For an idling cat qubit, cavity dephasing $\kappa_\phi \mathcal{D}[a^\dagger a]$ reduces at leading order in $|\alpha|$ to shifted-mode heating $\kappa_\phi |\alpha|^2 \mathcal{D}[\hat{I} \otimes \hat{b}^\dagger]$ (Chamberland et al. 2022, Appendix D, Eq. (D37)), which acts trivially on the logical qubit factor and therefore induces no idle phase flips (unlike dephasing during a rotating $\mathrm{CNOT}$ gate, where it combines with the gate rotation to produce logical phase errors; Appendix D).

## Depends on

- [Exponential bit-flip suppression and noise bias in stabilized cat qubits](exponential-bit-flip-suppression-in-stabilized-cat-qubits.md)
- [Bosonic single-photon loss and two-photon dissipation Lindbladian](../../../open-quantum-systems-and-lindblad-dynamics/bosonic-photon-loss-and-two-photon-dissipation-lindbladian.md)

## Proof depends on

- [Exponential bit-flip suppression and noise bias in stabilized cat qubits](exponential-bit-flip-suppression-in-stabilized-cat-qubits.md)
- [Second-order adiabatic elimination for open quantum systems](../../../open-quantum-systems-and-lindblad-dynamics/adiabatic-elimination-for-open-quantum-systems.md)

## Sources

- C. Chamberland et al., *Building a Fault-Tolerant Quantum Computer Using Concatenated Cat Codes*, PRX Quantum 3 (2022), 010329 (`arXiv:2012.04108`), Section II.A, Eqs. (4)–(5), Section III.A, and Appendix D, Eq. (D37). [https://doi.org/10.1103/PRXQuantum.3.010329](https://doi.org/10.1103/PRXQuantum.3.010329), [https://arxiv.org/abs/2012.04108](https://arxiv.org/abs/2012.04108)
- R. Lescanne et al., *Exponential suppression of bit-flips in a qubit encoded in an oscillator*, Nat. Phys. 16 (2020), 509–513 (`arXiv:1907.11729`). [https://doi.org/10.1038/s41567-020-0824-x](https://doi.org/10.1038/s41567-020-0824-x), [https://arxiv.org/abs/1907.11729](https://arxiv.org/abs/1907.11729)
