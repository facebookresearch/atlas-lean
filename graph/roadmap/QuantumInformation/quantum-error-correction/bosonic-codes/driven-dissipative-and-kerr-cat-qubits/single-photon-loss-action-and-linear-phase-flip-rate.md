# Single-photon loss action and linear phase-flip rate on cat qubits

For real $\alpha > 0$, $a|\mathcal{C}_\alpha^+\rangle = \alpha\sqrt{\tanh(\alpha^2)}\,|\mathcal{C}_\alpha^-\rangle$ and $a|\mathcal{C}_\alpha^-\rangle = \alpha\sqrt{\coth(\alpha^2)}\,|\mathcal{C}_\alpha^+\rangle$, so single-photon loss at rate $\kappa_1$ causes jumps between $|\mathcal{C}_\alpha^+\rangle$ and $|\mathcal{C}_\alpha^-\rangle$ (logical phase flips) at rate $|\alpha|^2\kappa_1$, linear in $|\alpha|^2$.

Let $\alpha > 0$ be real, let $|\mathcal{C}_\alpha^\pm\rangle = (|\alpha\rangle \pm |-\alpha\rangle)/\sqrt{2(1 \pm e^{-2\alpha^2})}$ be the orthonormal even and odd cat states spanning $\mathcal{C}_\alpha$, and fix the logical Pauli basis in which $|+_L\rangle = |\mathcal{C}_\alpha^+\rangle$, $|-_L\rangle = |\mathcal{C}_\alpha^-\rangle$, $|0_L\rangle = (|\mathcal{C}_\alpha^+\rangle + |\mathcal{C}_\alpha^-\rangle)/\sqrt{2}$, $|1_L\rangle = (|\mathcal{C}_\alpha^+\rangle - |\mathcal{C}_\alpha^-\rangle)/\sqrt{2}$, so that

$$
\bar{X} = |\mathcal{C}_\alpha^+\rangle\langle\mathcal{C}_\alpha^+| - |\mathcal{C}_\alpha^-\rangle\langle\mathcal{C}_\alpha^-|, \qquad \bar{Z} = |\mathcal{C}_\alpha^+\rangle\langle\mathcal{C}_\alpha^-| + |\mathcal{C}_\alpha^-\rangle\langle\mathcal{C}_\alpha^+|, \qquad \bar{Y} = i\bigl(|\mathcal{C}_\alpha^+\rangle\langle\mathcal{C}_\alpha^-| - |\mathcal{C}_\alpha^-\rangle\langle\mathcal{C}_\alpha^+|\bigr).
$$

**(Theorem, Mirrahimi et al. 2014, Section 2.1; Guillaud–Mirrahimi 2019, Section II.)**

**(1) Exact action of $a$ on the cat basis.** The annihilation operator $a$ leaves $\mathcal{C}_\alpha$ invariant and maps $|\mathcal{C}_\alpha^+\rangle \leftrightarrow |\mathcal{C}_\alpha^-\rangle$ as

$$
a|\mathcal{C}_\alpha^+\rangle = \alpha\sqrt{\tanh(\alpha^2)}\,|\mathcal{C}_\alpha^-\rangle, \qquad a|\mathcal{C}_\alpha^-\rangle = \alpha\sqrt{\coth(\alpha^2)}\,|\mathcal{C}_\alpha^+\rangle.
$$

**(2) Linear phase-flip rate.** Under single-photon loss $\kappa_1 \mathcal{D}[a]$, these jumps occur at rate $|\alpha|^2 \kappa_1$ (Mirrahimi et al. 2014, Section 2.1, where $|\mathcal{C}_\alpha^\pm\rangle$ are the logical $Z$ states and the jumps are called bit flips); in the basis above they are phase flips, whose rate increases only linearly with $|\alpha|^2$ (Guillaud–Mirrahimi 2019, Section II).

## Proof sketch

Because $a|\pm\alpha\rangle = \pm\alpha|\pm\alpha\rangle$, linearity gives $a(|\alpha\rangle \pm |-\alpha\rangle) = \alpha(|\alpha\rangle \mp |-\alpha\rangle)$. Dividing by $N_\pm = \sqrt{2(1 \pm e^{-2\alpha^2})}$ yields $a|\mathcal{C}_\alpha^\pm\rangle = \alpha (N_\mp / N_\pm) |\mathcal{C}_\alpha^\mp\rangle$. Since $(1 - e^{-2\alpha^2})/(1 + e^{-2\alpha^2}) = \tanh(\alpha^2)$, this gives $a|\mathcal{C}_\alpha^+\rangle = \alpha\sqrt{\tanh(\alpha^2)}\,|\mathcal{C}_\alpha^-\rangle$ and $a|\mathcal{C}_\alpha^-\rangle = \alpha\sqrt{\coth(\alpha^2)}\,|\mathcal{C}_\alpha^+\rangle$, swapping the logical $\bar{X}$ eigenstates at rate scaling linearly with $|\alpha|^2 \kappa_1$.

## Depends on

- [Exact two-dimensional dark code space of two-photon dissipation](two-photon-dissipation-dark-code-space.md)
- [Second-order adiabatic elimination for open quantum systems](../../../quantum-operations/open-quantum-systems-and-lindblad-dynamics/adiabatic-elimination-for-open-quantum-systems.md)

## Proof depends on

- [Exact two-dimensional dark code space of two-photon dissipation](two-photon-dissipation-dark-code-space.md)
- [Second-order adiabatic elimination for open quantum systems](../../../quantum-operations/open-quantum-systems-and-lindblad-dynamics/adiabatic-elimination-for-open-quantum-systems.md)
- [Inner product of Fock-space coherent states](../../../../Analysis/complex-analysis/analytic-function-spaces/fock-space/inner-fock-coherent-fock-coherent.md)

## Sources

- M. Mirrahimi et al., *Dynamically protected cat-qubits: a new paradigm for universal quantum computation*, New J. Phys. 16 (2014), 045014, Section 2.1. [https://doi.org/10.1088/1367-2630/16/4/045014](https://doi.org/10.1088/1367-2630/16/4/045014)
- J. Guillaud and M. Mirrahimi, *Repetition cat qubits for fault-tolerant quantum computation*, Phys. Rev. X 9 (2019), 041053, Section II. [https://doi.org/10.1103/PhysRevX.9.041053](https://doi.org/10.1103/PhysRevX.9.041053)
