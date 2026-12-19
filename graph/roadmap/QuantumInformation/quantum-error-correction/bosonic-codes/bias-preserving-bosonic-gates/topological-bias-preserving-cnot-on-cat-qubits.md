# Topological bias-preserving CNOT gate on cat qubits and continuous-variable bypass

For two bosonic cat modes, the conditional jump operator $L_{\mathrm{CX}}(t)$ has an exact instantaneous four-dimensional dark manifold $\mathcal{C}_\alpha(t)$ looping back to $\mathcal{C}_\alpha(0)$ at $t = T$; in the large-cat adiabatic approximation, this closed-loop transport bypasses the two-level no-go theorem and implements bias-preserving $\mathrm{CNOT}$ up to a control $Z$-rotation by $-\pi|\alpha|^2$.

Consider two bosonic modes $\mathcal{H} = \ell^2(\mathbb{N}) \otimes \ell^2(\mathbb{N})$ with annihilation operators $a_1$ (control) and $a_2$ (target) and real amplitude $\alpha > 0$. Take the linear rotation schedule $\theta(t) = \pi t / T$ over $t \in [0, T]$ (or a smooth schedule $\theta : [0, T] \to [0, \pi]$ with $\theta(0) = 0$ and $\theta(T) = \pi$).

**(Theorem, Guillaud–Mirrahimi 2019, Section IV.D and Table II; Puri et al. 2020, Results; Chamberland et al. 2022, Section III.B, Eq. (26).)** Define the time-dependent two-mode stabilization jump operators

$$
L_1 = a_1^2 - \alpha^2, \qquad L_{\mathrm{CX}}(t) = a_2^2 - \alpha^2 + \frac{\alpha}{2}\bigl(e^{2i\theta(t)} - 1\bigr)(a_1 - \alpha),
$$

together with the compensating feedforward rotation Hamiltonian

$$
H_{\mathrm{CX}}(t) = \frac{\dot{\theta}(t)}{4\alpha}\bigl(a_1 + a_1^\dagger - 2\alpha\bigr)\bigl(a_2^\dagger a_2 - \alpha^2\bigr)
$$

(whose Kerr-cat counterpart replaces $\mathcal{D}[L_{\mathrm{CX}}(t)]$ with $-K L_{\mathrm{CX}}(t)^\dagger L_{\mathrm{CX}}(t)$).

**(1) Exact instantaneous four-dimensional dark manifold.** At every time $t \in [0, T]$ and every finite $\alpha > 0$, the common kernel $\mathcal{C}_\alpha(t) = \ker(L_1) \cap \ker(L_{\mathrm{CX}}(t))$ is the exact four-dimensional code space

$$
\mathcal{C}_\alpha(t) = \operatorname{span}\bigl\{|\alpha\rangle \otimes |\alpha\rangle,\; |\alpha\rangle \otimes |-\alpha\rangle,\; |-\alpha\rangle \otimes |e^{i\theta(t)}\alpha\rangle,\; |-\alpha\rangle \otimes |-e^{i\theta(t)}\alpha\rangle\bigr\},
$$

which forms a closed loop in the Grassmannian of four-dimensional subspaces of $\ell^2(\mathbb{N})^{\otimes 2}$ with $\mathcal{C}_\alpha(T) = \mathcal{C}_\alpha(0)$.

**(2) Large-cat adiabatic holonomy and bypass of the two-level no-go theorem.** Because $|\alpha\rangle$ and $|-\alpha\rangle$ are non-orthogonal at finite $\alpha$ ($|\langle\alpha|-\alpha\rangle| = e^{-2\alpha^2}$), a conditional coherent-state swap cannot be exact for finite $\alpha$. In the large-cat, adiabatic regime ($|\alpha|$ large and $\kappa_2 |\alpha|^2 T \gg 1$, where $|0_L\rangle = |\alpha\rangle + O(e^{-2\alpha^2})$, $|1_L\rangle = |-\alpha\rangle + O(e^{-2\alpha^2})$, and the projection of $(a_1 + a_1^\dagger - 2\alpha)/(4\alpha)$ onto $\mathcal{C}_\alpha$ approaches $-\frac{1}{2}(I - \bar{Z}_1)$ up to $O(e^{-2\alpha^2})$), adiabatic transport under $\mathcal{L}_{\mathrm{CX}}(t)$ and $H_{\mathrm{CX}}(t)$ over $[0, T]$ approximately swaps $|0_L\rangle_2 \leftrightarrow |1_L\rangle_2$ on the $|1_L\rangle_1$ branch while leaving the $|0_L\rangle_1$ branch fixed, bypassing the finite-dimensional connectedness obstruction on $\mathbb{C}^4$. On the $|1_L\rangle_1$ branch, the transported state acquires the relative geometric phase $e^{-i\pi|\alpha|^2}$ (Chamberland et al. 2022, Section III.B, Eq. (26)), implementing logical $\mathrm{CNOT}_{1 \to 2}$ up to a deterministic control $Z$-rotation by angle $-\pi|\alpha|^2$ under the convention $Z(\theta) = e^{-i\theta\bar{Z}/2}$ (up to global phase; trivial when $|\alpha|^2$ is an even integer).

**(3) Bias preservation in the large-cat adiabatic approximation.** At every intermediate time $t \in [0, T]$, the two target coherent states $|\pm e^{i\theta(t)}\alpha\rangle$ remain separated by phase-space distance $2\alpha$ (overlap $e^{-2\alpha^2}$). In the large-cat adiabatic approximation of Guillaud–Mirrahimi (2019, Section IV.D and Section VI.C), single-photon loss $a_2$ maps dominantly to logical $Z$-type errors at $t = T$ while errors containing $X$ or $Y$ Pauli factors remain exponentially suppressed in $|\alpha|^2$ throughout the gate (finite-$\alpha$ corrections of order $O(e^{-2\alpha^2})$ from $\tanh(\alpha^2) \neq \coth(\alpha^2)$ enter below this exponentially suppressed floor).

## Proof sketch

Substituting $a_1|\alpha\rangle = \alpha|\alpha\rangle$ into $L_{\mathrm{CX}}(t)$ gives $L_{\mathrm{CX}}(t)(|\alpha\rangle \otimes |\pm\alpha\rangle) = |\alpha\rangle \otimes (a_2^2 - \alpha^2)|\pm\alpha\rangle = 0$, and substituting $a_1|-\alpha\rangle = -\alpha|-\alpha\rangle$ gives $L_{\mathrm{CX}}(t)(|-\alpha\rangle \otimes |\pm e^{i\theta(t)}\alpha\rangle) = |-\alpha\rangle \otimes (a_2^2 - e^{2i\theta(t)}\alpha^2)|\pm e^{i\theta(t)}\alpha\rangle = 0$, proving (1) exactly for every $\alpha > 0$. In the large-cat adiabatic approximation, the Zeno projection of $(a_1 + a_1^\dagger - 2\alpha)/(4\alpha)$ onto $\mathcal{C}_\alpha$ approaches $-|1_L\rangle\langle 1_L| + O(e^{-2\alpha^2})$, so $H_{\mathrm{CX}}(t)$ tracks the rotating dark states on the $|1_L\rangle_1$ branch with leading geometric phase $e^{-i\pi|\alpha|^2}$ on $|1_L\rangle_1$ (Chamberland et al. 2022, Section III.B, Eq. (26)) while maintaining coherent-state separation $2\alpha$ along the path (Guillaud–Mirrahimi 2019, Section IV.D).

## Depends on

- [No-go theorem for continuous bias-preserving CNOT on two-level qubits](no-go-theorem-for-bias-preserving-cnot-on-two-level-qubits.md)
- [Exact two-dimensional dark code space of two-photon dissipation](../driven-dissipative-and-kerr-cat-qubits/two-photon-dissipation-dark-code-space.md)
- [Weyl displacement operators and phase-space commutation relations](../weyl-displacement-operators-and-phase-space-commutation.md)

## Proof depends on

- [Exact two-dimensional dark code space of two-photon dissipation](../driven-dissipative-and-kerr-cat-qubits/two-photon-dissipation-dark-code-space.md)
- [Second-order adiabatic elimination for open quantum systems](../../../open-quantum-systems-and-lindblad-dynamics/adiabatic-elimination-for-open-quantum-systems.md)
- [Exponential bit-flip suppression and noise bias in stabilized cat qubits](../driven-dissipative-and-kerr-cat-qubits/exponential-bit-flip-suppression-in-stabilized-cat-qubits.md)

## Sources

- J. Guillaud and M. Mirrahimi, *Repetition cat qubits for fault-tolerant quantum computation*, Phys. Rev. X 9 (2019), 041053 (`arXiv:1904.09474`), Section IV.D, Section VI.C, and Table II. [https://doi.org/10.1103/PhysRevX.9.041053](https://doi.org/10.1103/PhysRevX.9.041053), [https://arxiv.org/abs/1904.09474](https://arxiv.org/abs/1904.09474)
- C. Chamberland et al., *Building a Fault-Tolerant Quantum Computer Using Concatenated Cat Codes*, PRX Quantum 3 (2022), 010329 (`arXiv:2012.04108`), Section III.B, Eq. (26). [https://doi.org/10.1103/PRXQuantum.3.010329](https://doi.org/10.1103/PRXQuantum.3.010329), [https://arxiv.org/abs/2012.04108](https://arxiv.org/abs/2012.04108)
- S. Puri et al., *Bias-preserving gates with stabilized cat qubits*, Sci. Adv. 6 (2020), eaay5901 (`arXiv:1905.00450`), Results. [https://doi.org/10.1126/sciadv.aay5901](https://doi.org/10.1126/sciadv.aay5901), [https://arxiv.org/abs/1905.00450](https://arxiv.org/abs/1905.00450)
