# Zeno and adiabatic $Z(\theta)$ rotation on stabilized cat qubits

For a stabilized cat qubit with resonant drive $H_Z = \varepsilon_Z(a + a^\dagger)$, exact compression onto $\mathcal{C}_\alpha$ gives $P_{\mathcal{C}_\alpha} H_Z P_{\mathcal{C}_\alpha} = \frac{2\alpha\varepsilon_Z}{\sqrt{1 - e^{-4\alpha^2}}}\bar{Z}$; at leading order in the Zeno/adiabatic limit ($|\varepsilon_Z| \ll \kappa_2$ or $4K|\alpha|^2$), this implements a bias-preserving $Z(\theta)$ gate.

Let $\alpha > 0$ be real, let $\mathcal{C}_\alpha = \operatorname{span}\{|\mathcal{C}_\alpha^+\rangle, |\mathcal{C}_\alpha^-\rangle\}$ be stabilized by $\mathcal{L}_2 = \kappa_2 \mathcal{D}[a^2 - \alpha^2]$ ($\kappa_2 > 0$) or by $H_K = -K(a^{\dagger 2} - \alpha^2)(a^2 - \alpha^2)$ ($K > 0$), and apply the resonant single-photon drive Hamiltonian

$$
H_Z = \varepsilon_Z (a + a^\dagger), \qquad \varepsilon_Z \in \mathbb{R}.
$$

**(Theorem, Mirrahimi et al. 2014, Section 3.1; Guillaud–Mirrahimi 2019, Section IV.F; Puri et al. 2020, Eqs. (6)–(7) and following discussion; Grimm et al. 2020.)**

**(1) Exact Zeno compression onto $\mathcal{C}_\alpha$.** The orthogonal projection of $H_Z$ onto the cat code space $\mathcal{C}_\alpha$ is strictly proportional to the logical Pauli operator $\bar{Z} = |\mathcal{C}_\alpha^+\rangle\langle\mathcal{C}_\alpha^-| + |\mathcal{C}_\alpha^-\rangle\langle\mathcal{C}_\alpha^+|$ with zero $\bar{X}$ or $\bar{Y}$ components (Puri et al. 2020, Eqs. (6)–(7)):

$$
P_{\mathcal{C}_\alpha} H_Z P_{\mathcal{C}_\alpha} = \frac{2 \alpha \varepsilon_Z}{\sqrt{1 - e^{-4\alpha^2}}}\, \bar{Z} = 2\alpha\varepsilon_Z\bigl(1 + O(e^{-4\alpha^2})\bigr)\,\bar{Z}.
$$

**(2) Leading-order Zeno/adiabatic $Z(\theta)$ gate.** Because the creation operator $a^\dagger$ couples $\mathcal{C}_\alpha$ to excited states outside the code space (Puri et al. 2020, discussion after Eq. (6)), the full finite-drive evolution differs from the exact compressed rotation by higher-order leakage corrections. At leading order in the Zeno/adiabatic limit $|\varepsilon_Z| \ll \kappa_2$ (for dissipative cats; Guillaud–Mirrahimi 2019, Section IV.F; Mirrahimi et al. 2014, Section 3.1) or $|\varepsilon_Z| \ll 4 K \alpha^2$ (for Kerr cats, where the spectral gap is $\Delta_{\mathrm{gap}} \approx 4 K \alpha^2$), evolving under $\mathcal{L}_2 - i[H_Z, \cdot]$ (or $H_K + H_Z$) for duration $T > 0$ satisfying $2\alpha\varepsilon_Z T (1 - e^{-4\alpha^2})^{-1/2} = \theta / 2$ implements the logical rotation

$$
Z(\theta) = \exp\!\left(-i \frac{\theta}{2} \bar{Z}\right)
$$

(note: Guillaud–Mirrahimi 2019 use the sign convention $Z(\theta) = \exp(+i\theta Z / 2)$), preserving the exponential bit-flip suppression of the idling cat qubit.

## Proof sketch

Using $a|\mathcal{C}_\alpha^+\rangle = \alpha\sqrt{\tanh(\alpha^2)}\,|\mathcal{C}_\alpha^-\rangle$ and $a|\mathcal{C}_\alpha^-\rangle = \alpha\sqrt{\coth(\alpha^2)}\,|\mathcal{C}_\alpha^+\rangle$, the off-diagonal matrix element is $\langle \mathcal{C}_\alpha^+ | (a + a^\dagger) | \mathcal{C}_\alpha^- \rangle = \alpha(\sqrt{\coth\alpha^2} + \sqrt{\tanh\alpha^2}) = 2\alpha / \sqrt{1 - e^{-4\alpha^2}}$, while diagonal elements vanish by photon-number parity, proving the exact compression identity (1). Although $a^\dagger$ does not leave $\mathcal{C}_\alpha$ invariant, dissipative quantum Zeno dynamics (respectively, first-order degenerate perturbation theory inside $\ker(H_K)$) suppresses transitions out of $\mathcal{C}_\alpha$ in the limit $|\varepsilon_Z| \ll \kappa_2$ (respectively $|\varepsilon_Z| \ll 4K\alpha^2$), yielding the compressed rotation $Z(\theta)$ at leading order.

## Depends on

- [Bias-preserving quantum gate and continuous evolution](bias-preserving-quantum-gate-and-channel.md)
- [Quantum Zeno dynamics and projected evolution](../../../open-quantum-systems-and-lindblad-dynamics/quantum-zeno-dynamics-and-projected-evolution.md)
- [Exact two-dimensional dark code space of two-photon dissipation](../driven-dissipative-and-kerr-cat-qubits/two-photon-dissipation-dark-code-space.md)
- [Kerr-cat Hamiltonian and exact two-fold degenerate cat manifold](../driven-dissipative-and-kerr-cat-qubits/kerr-cat-hamiltonian-and-degenerate-ground-manifold.md)

## Proof depends on

- [Quantum Zeno dynamics and projected evolution](../../../open-quantum-systems-and-lindblad-dynamics/quantum-zeno-dynamics-and-projected-evolution.md)
- [Single-photon loss action and linear phase-flip rate on cat qubits](../driven-dissipative-and-kerr-cat-qubits/single-photon-loss-action-and-linear-phase-flip-rate.md)

## Sources

- M. Mirrahimi et al., *Dynamically protected cat-qubits: a new paradigm for universal quantum computation*, New J. Phys. 16 (2014), 045014, Section 3.1. [https://doi.org/10.1088/1367-2630/16/4/045014](https://doi.org/10.1088/1367-2630/16/4/045014)
- J. Guillaud and M. Mirrahimi, *Repetition cat qubits for fault-tolerant quantum computation*, Phys. Rev. X 9 (2019), 041053, Section IV.F. [https://doi.org/10.1103/PhysRevX.9.041053](https://doi.org/10.1103/PhysRevX.9.041053)
- S. Puri et al., *Bias-preserving gates with stabilized cat qubits*, Sci. Adv. 6 (2020), eaay5901 (`arXiv:1905.00450`), Results, Eqs. (6)–(7). [https://doi.org/10.1126/sciadv.aay5901](https://doi.org/10.1126/sciadv.aay5901), [https://arxiv.org/abs/1905.00450](https://arxiv.org/abs/1905.00450)
- A. Grimm et al., *Stabilization and operation of a Kerr-cat qubit*, Nature 584 (2020), 205–209. [https://doi.org/10.1038/s41586-020-2587-z](https://doi.org/10.1038/s41586-020-2587-z)
