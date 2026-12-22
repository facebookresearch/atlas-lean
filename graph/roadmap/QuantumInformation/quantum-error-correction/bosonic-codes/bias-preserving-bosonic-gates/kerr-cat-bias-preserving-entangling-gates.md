# Kerr-cat bias-preserving entangling gates and counter-diabatic acceleration

In Hamiltonian-stabilized Kerr-cat qubits, beam-splitter coupling induces bias-preserving $ZZ(\theta)$ rotations while conditional Kerr drives and derivative-based leakage suppression overcome non-adiabatic errors to enable fast bias-preserving $Z$, $ZZ$, and $\mathrm{CX}$ gates with high fidelity and noise bias.

Consider two Kerr-cat oscillators stabilized by $H_{K,1} + H_{K,2}$ ($K > 0$, $|\alpha| > 0$) coupled via a tunable beam-splitter interaction $H_{ZZ} = g(a_1^\dagger a_2 + a_1 a_2^\dagger)$ or time-dependent conditional two-photon drives implementing $\mathrm{CNOT}$ ($\mathrm{CX}$).

**(Frontier Umbrella Target.)** Under weak beam-splitter coupling $|g| \ll 4 K |\alpha|^2$, the projected Hamiltonian inside $\mathcal{C}_\alpha^{\otimes 2}$ realizes a bias-preserving $ZZ(\theta)$ gate via $P_{\mathcal{C}} H_{ZZ} P_{\mathcal{C}} = 2 g |\alpha|^2 \bar{Z}_1 \bar{Z}_2 + O(g|\alpha|^2 e^{-2|\alpha|^2})$ (Puri et al. 2020, Results), while derivative-based leakage suppression (counter-diabatic / DRAG-like control) reduces non-adiabatic leakage into excited Kerr-cat levels during bias-preserving $Z$, $ZZ$, and $\mathrm{CX}$ ($\mathrm{CNOT}$) gates, improving gate fidelity while maintaining high noise bias at faster gate speeds (Xu et al. 2022, Fig. 3).

## Expansion

This is an umbrella frontier node. A complete expansion adds self-contained pages for:

- **Projected $ZZ(\theta)$ gate for Kerr cats:** Exact evaluation of $P_{\mathcal{C}_\alpha}^{\otimes 2}(a_1^\dagger a_2 + a_1 a_2^\dagger)P_{\mathcal{C}_\alpha}^{\otimes 2}$ and leakage analysis in the weak-coupling regime $|g| \ll 4 K |\alpha|^2$ (Puri et al. 2020, Results; Grimm et al. 2020).
- **Kerr-cat bias-preserving $Z$, $ZZ$, and $\mathrm{CX}$ gates with derivative-based leakage suppression:** Counter-diabatic / derivative-based control eliminating leading diabatic transitions out of the Kerr-cat manifold and enabling faster bias-preserving $Z$, $ZZ$, and $\mathrm{CX}$ gates without sacrificing exponential bit-flip bias (Xu et al. 2022, Phys. Rev. Research 4, 013082, Fig. 3).
- **Noisy circuit-level gate error budget:** Channel-fidelity and bias-preservation analysis under simultaneous single-photon loss, thermal excitation, and residual cross-Kerr coupling.

## Depends on

- [Kerr-cat displaced-frame Hamiltonian and large-amplitude energy gap](../driven-dissipative-and-kerr-cat-qubits/kerr-cat-displaced-frame-energy-gap.md)
- [Topological bias-preserving CNOT gate on cat qubits and continuous-variable bypass](topological-bias-preserving-cnot-on-cat-qubits.md)
- [Non-adiabatic gate error scaling and optimal gate duration for dissipative cat gates](non-adiabatic-gate-error-scaling-and-optimal-gate-duration.md)

## Proof depends on

- [Kerr-cat displaced-frame Hamiltonian and large-amplitude energy gap](../driven-dissipative-and-kerr-cat-qubits/kerr-cat-displaced-frame-energy-gap.md)
- [Non-adiabatic gate error scaling and optimal gate duration for dissipative cat gates](non-adiabatic-gate-error-scaling-and-optimal-gate-duration.md)

## Sources

- S. Puri et al., *Bias-preserving gates with stabilized cat qubits*, Sci. Adv. 6 (2020), eaay5901 (`arXiv:1905.00450`), Results, Eqs. (4)–(8). [https://doi.org/10.1126/sciadv.aay5901](https://doi.org/10.1126/sciadv.aay5901), [https://arxiv.org/abs/1905.00450](https://arxiv.org/abs/1905.00450)
- Q. Xu, J. K. Iverson, F. G. S. L. Brandão and L. Jiang, *Engineering fast bias-preserving gates on stabilized cat qubits*, Phys. Rev. Research 4 (2022), 013082 (`arXiv:2105.13908`), Fig. 3. [https://doi.org/10.1103/PhysRevResearch.4.013082](https://doi.org/10.1103/PhysRevResearch.4.013082), [https://arxiv.org/abs/2105.13908](https://arxiv.org/abs/2105.13908)
