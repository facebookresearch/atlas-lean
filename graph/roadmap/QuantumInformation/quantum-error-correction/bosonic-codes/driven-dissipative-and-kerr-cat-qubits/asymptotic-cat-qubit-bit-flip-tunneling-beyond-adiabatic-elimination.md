# Asymptotic cat-qubit bit-flip tunneling beyond adiabatic elimination

This frontier node outlines the program of rigorously characterizing bit-flip rates and spectral gaps of stabilized dissipative and Kerr cat qubits beyond lowest-order adiabatic elimination, including full infinite-dimensional master-equation asymptotics and crossover to non-correctable error floors.

Consider the infinite-dimensional bosonic master equation $\dot{\rho} = \mathcal{L}_2(\rho) + \mathcal{L}_{\mathrm{noise}}(\rho)$ on $\mathcal{T}_1(\ell^2(\mathbb{N}))$ (or Kerr-cat dynamics with weak dissipation) at large amplitude $|\alpha| \gg 1$ beyond lowest-order projection onto $\mathcal{C}_\alpha$.

**(Frontier Umbrella Target.)** In the driven-dissipative model without thermal gain or Kerr nonlinearity, Chamberland et al. (2022, Section II.A, Eqs. (4)–(5)) give the bit-flip scaling $e^{-c|\alpha|^2}$ ($2 \le c \le 4$ for single-photon loss and $c = 2$ for dephasing) when the confinement rate exceeds the error rate, while Lescanne et al. (2020, Fig. 3) report finite-range experimental bit-flip times growing exponentially up to $|\alpha|^2 \approx 3.5$ before saturating due to thermal excitation of the readout transmon. Establishing rigorous non-perturbative spectral-gap bounds, exact large-$|\alpha|$ bit-flip asymptotics including thermal gain, and double-well tunneling rates for dissipative and Kerr cat qubits remains to be decomposed into settled component results below.

## Expansion

This is an umbrella frontier node. A complete expansion breaks it into concrete, source-settled results:

- **Spectral gap of the pure two-photon Lindbladian $\mathcal{L}_2$:** Quantitative lower bound on the convergence rate of $\mathcal{L}_2 = \kappa_2 \mathcal{D}[a^2 - \alpha^2]$ toward $\mathcal{S}(\mathcal{C}_\alpha)$ on the weighted trace-class space $\mathcal{K}_L(\mathcal{H})$ as a function of $|\alpha|^2$ (building on Azouit–Sarlette–Rouchon 2016, Theorem 2).
- **Shifted-Fock perturbation expansion for driven-dissipative bit-flip rates:** Systematic evaluation of bit-flip rates under $\mathcal{L}_2 + \kappa_1 \mathcal{D}[a] + \kappa_\phi \mathcal{D}[\hat{n}]$ (and extensions with thermal gain $n_{\mathrm{th}} > 0$) using the shifted Fock basis and higher-order adiabatic elimination (Chamberland et al. 2022, Appendices C–D).
- **Kerr-cat double-well tunneling and thermal activation:** Characterization of excited-level multiphoton transition rates in the Kerr-cat metapotential and the crossover between coherent tunneling and dissipative heating (Grimm et al. 2020; Puri et al. 2020).

## Depends on

- [Exponential bit-flip suppression and noise bias in stabilized cat qubits](exponential-bit-flip-suppression-in-stabilized-cat-qubits.md)
- [Cavity dephasing and single-photon loss in stabilized cat qubits](thermal-and-dephasing-heating-effects-in-cat-qubits.md)
- [Trace-class operators on an arbitrary Hilbert space](../../../../Analysis/operator-theory/spectral-theory/trace-class-and-traces/trace-class-operators.md)

## Proof depends on

- [Exponential bit-flip suppression and noise bias in stabilized cat qubits](exponential-bit-flip-suppression-in-stabilized-cat-qubits.md)
- [Cavity dephasing and single-photon loss in stabilized cat qubits](thermal-and-dephasing-heating-effects-in-cat-qubits.md)
- [Kerr-cat displaced-frame Hamiltonian and large-amplitude energy gap](kerr-cat-displaced-frame-energy-gap.md)

## Sources

- C. Chamberland et al., *Building a Fault-Tolerant Quantum Computer Using Concatenated Cat Codes*, PRX Quantum 3 (2022), 010329 (`arXiv:2012.04108`), Section II.A, Eqs. (4)–(5), and Appendices C–D. [https://doi.org/10.1103/PRXQuantum.3.010329](https://doi.org/10.1103/PRXQuantum.3.010329), [https://arxiv.org/abs/2012.04108](https://arxiv.org/abs/2012.04108)
- R. Azouit, A. Sarlette and P. Rouchon, *Well-posedness and convergence of the Lindblad master equation for a quantum harmonic oscillator with multi-photon drive and damping*, ESAIM: COCV 22 (2016), 1353–1369 (`arXiv:1511.03898`). [https://doi.org/10.1051/cocv/2016050](https://doi.org/10.1051/cocv/2016050), [https://arxiv.org/abs/1511.03898](https://arxiv.org/abs/1511.03898)
- R. Lescanne et al., *Exponential suppression of bit-flips in a qubit encoded in an oscillator*, Nat. Phys. 16 (2020), 509–513 (`arXiv:1907.11729`), Fig. 3. [https://doi.org/10.1038/s41567-020-0824-x](https://doi.org/10.1038/s41567-020-0824-x), [https://arxiv.org/abs/1907.11729](https://arxiv.org/abs/1907.11729)
