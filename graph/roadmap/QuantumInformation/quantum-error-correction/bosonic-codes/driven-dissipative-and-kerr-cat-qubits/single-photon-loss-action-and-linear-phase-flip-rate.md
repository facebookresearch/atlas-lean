# Single-photon loss action and linear phase-flip rate on cat qubits

For real $\alpha > 0$, $a|\mathcal{C}_\alpha^+\rangle = \alpha\sqrt{\tanh(\alpha^2)}\,|\mathcal{C}_\alpha^-\rangle$ and $a|\mathcal{C}_\alpha^-\rangle = \alpha\sqrt{\coth(\alpha^2)}\,|\mathcal{C}_\alpha^+\rangle$, giving unequal finite-$\alpha$ jump intensities $\kappa_1\alpha^2\tanh(\alpha^2)$ and $\kappa_1\alpha^2\coth(\alpha^2)$ that approach the leading large-cat phase-flip rate $\alpha^2\kappa_1$.

Let $\alpha > 0$ be real, let $|\mathcal{C}_\alpha^\pm\rangle = (|\alpha\rangle \pm |-\alpha\rangle)/\sqrt{2(1 \pm e^{-2\alpha^2})}$ be the orthonormal even and odd cat states spanning $\mathcal{C}_\alpha$, and fix the logical Pauli basis in which $|+_L\rangle = |\mathcal{C}_\alpha^+\rangle$, $|-_L\rangle = |\mathcal{C}_\alpha^-\rangle$, $|0_L\rangle = (|\mathcal{C}_\alpha^+\rangle + |\mathcal{C}_\alpha^-\rangle)/\sqrt{2}$, $|1_L\rangle = (|\mathcal{C}_\alpha^+\rangle - |\mathcal{C}_\alpha^-\rangle)/\sqrt{2}$, so that

$$
\bar{X} = |\mathcal{C}_\alpha^+\rangle\langle\mathcal{C}_\alpha^+| - |\mathcal{C}_\alpha^-\rangle\langle\mathcal{C}_\alpha^-|, \qquad \bar{Z} = |\mathcal{C}_\alpha^+\rangle\langle\mathcal{C}_\alpha^-| + |\mathcal{C}_\alpha^-\rangle\langle\mathcal{C}_\alpha^+|, \qquad \bar{Y} = i\bigl(|\mathcal{C}_\alpha^+\rangle\langle\mathcal{C}_\alpha^-| - |\mathcal{C}_\alpha^-\rangle\langle\mathcal{C}_\alpha^+|\bigr).
$$

**(Theorem, Mirrahimi et al. 2014, Section 2.1; Guillaud–Mirrahimi 2019, Section II; Puri et al. 2020, Eq. (6).)**

**(1) Exact action of $a$ on the cat basis.** The annihilation operator $a$ leaves $\mathcal{C}_\alpha$ invariant and maps $|\mathcal{C}_\alpha^+\rangle \leftrightarrow |\mathcal{C}_\alpha^-\rangle$ as

$$
a|\mathcal{C}_\alpha^+\rangle = \alpha\sqrt{\tanh(\alpha^2)}\,|\mathcal{C}_\alpha^-\rangle, \qquad a|\mathcal{C}_\alpha^-\rangle = \alpha\sqrt{\coth(\alpha^2)}\,|\mathcal{C}_\alpha^+\rangle.
$$

Consequently, under single-photon loss $\kappa_1 \mathcal{D}[a]$, the instantaneous jump intensities $\kappa_1 \|a|\mathcal{C}_\alpha^\pm\rangle\|^2$ are unequal at finite amplitude: $\kappa_1 \alpha^2 \tanh(\alpha^2)$ on $|\mathcal{C}_\alpha^+\rangle$ and $\kappa_1 \alpha^2 \coth(\alpha^2)$ on $|\mathcal{C}_\alpha^-\rangle$.

**(2) Leading large-cat linear phase-flip scaling.** As $|\alpha|^2$ grows, $\tanh(\alpha^2) = 1 - 2e^{-2\alpha^2} + O(e^{-4\alpha^2})$ and $\coth(\alpha^2) = 1 + 2e^{-2\alpha^2} + O(e^{-4\alpha^2})$ both converge exponentially to $1$, so the projected annihilation operator approaches $\alpha \bar{Z}$ up to $O(\alpha e^{-2\alpha^2})$ and single-photon loss induces logical phase flips at the leading large-cat rate $\alpha^2 \kappa_1$, increasing linearly with the mean photon number $|\alpha|^2$ (Mirrahimi et al. 2014, Section 2.1, where $|\mathcal{C}_\alpha^\pm\rangle$ are the logical $Z$ states and the jumps are called bit flips; Guillaud–Mirrahimi 2019, Section II; Puri et al. 2020, Eq. (6)).

## Proof sketch

Because $a|\pm\alpha\rangle = \pm\alpha|\pm\alpha\rangle$, linearity gives $a(|\alpha\rangle \pm |-\alpha\rangle) = \alpha(|\alpha\rangle \mp |-\alpha\rangle)$. Dividing by $N_\pm = \sqrt{2(1 \pm e^{-2\alpha^2})}$ yields $a|\mathcal{C}_\alpha^\pm\rangle = \alpha (N_\mp / N_\pm) |\mathcal{C}_\alpha^\mp\rangle$. Since $(1 - e^{-2\alpha^2})/(1 + e^{-2\alpha^2}) = \tanh(\alpha^2)$, this gives $a|\mathcal{C}_\alpha^+\rangle = \alpha\sqrt{\tanh(\alpha^2)}\,|\mathcal{C}_\alpha^-\rangle$ and $a|\mathcal{C}_\alpha^-\rangle = \alpha\sqrt{\coth(\alpha^2)}\,|\mathcal{C}_\alpha^+\rangle$, with squared norms $\alpha^2\tanh(\alpha^2)$ and $\alpha^2\coth(\alpha^2)$ both approaching $\alpha^2$ exponentially for large $\alpha^2$.

## Depends on

- [Exact two-dimensional dark code space of two-photon dissipation](two-photon-dissipation-dark-code-space.md)
- [Second-order adiabatic elimination for open quantum systems](../../../open-quantum-systems-and-lindblad-dynamics/adiabatic-elimination-for-open-quantum-systems.md)

## Proof depends on

- [Exact two-dimensional dark code space of two-photon dissipation](two-photon-dissipation-dark-code-space.md)
- [Second-order adiabatic elimination for open quantum systems](../../../open-quantum-systems-and-lindblad-dynamics/adiabatic-elimination-for-open-quantum-systems.md)
- [Inner product of Fock-space coherent states](../../../../Analysis/complex-analysis/analytic-function-spaces/fock-space/inner-fock-coherent-fock-coherent.md)

## Sources

- M. Mirrahimi et al., *Dynamically protected cat-qubits: a new paradigm for universal quantum computation*, New J. Phys. 16 (2014), 045014, Section 2.1. [https://doi.org/10.1088/1367-2630/16/4/045014](https://doi.org/10.1088/1367-2630/16/4/045014)
- J. Guillaud and M. Mirrahimi, *Repetition cat qubits for fault-tolerant quantum computation*, Phys. Rev. X 9 (2019), 041053, Section II. [https://doi.org/10.1103/PhysRevX.9.041053](https://doi.org/10.1103/PhysRevX.9.041053)
- S. Puri et al., *Bias-preserving gates with stabilized cat qubits*, Sci. Adv. 6 (2020), eaay5901 (`arXiv:1905.00450`), Eq. (6). [https://doi.org/10.1126/sciadv.aay5901](https://doi.org/10.1126/sciadv.aay5901), [https://arxiv.org/abs/1905.00450](https://arxiv.org/abs/1905.00450)
