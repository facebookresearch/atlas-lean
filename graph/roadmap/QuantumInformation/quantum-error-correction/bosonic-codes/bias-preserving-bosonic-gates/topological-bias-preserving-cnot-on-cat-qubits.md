# Topological bias-preserving CNOT gate on cat qubits and continuous-variable bypass

Embedding two qubits in bosonic oscillators bypasses the two-level bias-preserving CNOT no-go theorem: adiabatically rotating the target cat's phase space by $\pi$ conditioned on the control mode occupying $|-\alpha\rangle$ implements $\mathrm{CNOT}$ (up to a deterministic control $Z$-rotation by $\pi|\alpha|^2$) while maintaining separation $2|\alpha|$ at all times.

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

**(1) Instantaneous four-dimensional dark manifold.** At every time $t \in [0, T]$, the common kernel $\mathcal{C}_\alpha(t) = \ker(L_1) \cap \ker(L_{\mathrm{CX}}(t))$ is the exact four-dimensional code space

$$
\mathcal{C}_\alpha(t) = \operatorname{span}\bigl\{|\alpha\rangle \otimes |\alpha\rangle,\; |\alpha\rangle \otimes |-\alpha\rangle,\; |-\alpha\rangle \otimes |e^{i\theta(t)}\alpha\rangle,\; |-\alpha\rangle \otimes |-e^{i\theta(t)}\alpha\rangle\bigr\},
$$

which forms a closed loop in the Grassmannian of four-dimensional subspaces of $\ell^2(\mathbb{N})^{\otimes 2}$ ($\mathcal{C}_\alpha(T) = \mathcal{C}_\alpha(0)$).

**(2) Topological holonomy and bypass of the two-level no-go theorem.** Because $(a_1 + a_1^\dagger - 2\alpha)/(4\alpha)$ has expectation $0$ on $|\alpha\rangle$ and $-1$ on $|-\alpha\rangle$, the feedforward term $H_{\mathrm{CX}}(t)$ approximately drives the target rotation $-\dot{\theta}(t)(a_2^\dagger a_2 - \alpha^2)$ on the $|-\alpha\rangle_1$ branch, tracking $|\pm e^{i\theta(t)}\alpha\rangle_2$ at rate $\dot{\theta}(t)$. Since $|e^{i\pi}\alpha\rangle = |-\alpha\rangle$ and $|-e^{i\pi}\alpha\rangle = |\alpha\rangle$, adiabatic transport over $[0, T]$ swaps $|\alpha\rangle \leftrightarrow |-\alpha\rangle$ on the target mode when the control mode is $|-\alpha\rangle$ and acts as the identity when the control mode is $|\alpha\rangle$, implementing logical $\mathrm{CNOT}_{1 \to 2}$ on $\mathcal{C}_\alpha(0)$ up to a deterministic rotation of the control cat qubit about its $Z$ axis by the geometric phase $\pi|\alpha|^2$, which is trivial when $|\alpha|^2$ is an even integer (Guillaud–Mirrahimi 2019, Section IV.D; Chamberland et al. 2022, Section III.B, Eq. (26)).

**(3) Bias preservation throughout the gate.** At every intermediate time $t \in [0, T]$, the two target coherent states $|\pm e^{i\theta(t)}\alpha\rangle$ remain separated by phase-space distance $2\alpha$ (overlap $e^{-2\alpha^2}$), so single-photon loss $a_2$ acts inside $\mathcal{C}_\alpha(t)$ as pure dephasing propagating to logical $Z$-type errors at $t = T$, keeping bit-flip errors exponentially suppressed in $|\alpha|^2$ during the entire gate.

## Proof sketch

Substituting $a_1|\alpha\rangle = \alpha|\alpha\rangle$ into $L_{\mathrm{CX}}(t)$ gives $L_{\mathrm{CX}}(t)(|\alpha\rangle \otimes |\pm\alpha\rangle) = |\alpha\rangle \otimes (a_2^2 - \alpha^2)|\pm\alpha\rangle = 0$. Substituting $a_1|-\alpha\rangle = -\alpha|-\alpha\rangle$ gives $L_{\mathrm{CX}}(t)(|-\alpha\rangle \otimes |\pm e^{i\theta(t)}\alpha\rangle) = |-\alpha\rangle \otimes (a_2^2 - e^{2i\theta(t)}\alpha^2)|\pm e^{i\theta(t)}\alpha\rangle = 0$. Similarly, $\langle \alpha | (a_1 + a_1^\dagger - 2\alpha) | \alpha \rangle = 0$ and $\langle -\alpha | (a_1 + a_1^\dagger - 2\alpha) | -\alpha \rangle = -4\alpha$, so dividing by $4\alpha$ supplies the conditional target rotation rate $-\dot{\theta}(t)$ on the $|-\alpha\rangle_1$ branch; the closed-loop phase-space transport of $|\pm e^{i\theta(t)}\alpha\rangle$ around radius $\alpha$ acquires the geometric phase $\pi|\alpha|^2$ on the $|-\alpha\rangle_1$ branch and bypasses the finite-dimensional connectedness obstruction on $\mathbb{C}^4$.

## Depends on

- [No-go theorem for continuous bias-preserving CNOT on two-level qubits](no-go-theorem-for-bias-preserving-cnot-on-two-level-qubits.md)
- [Exact two-dimensional dark code space of two-photon dissipation](../driven-dissipative-and-kerr-cat-qubits/two-photon-dissipation-dark-code-space.md)
- [Weyl displacement operators and phase-space commutation relations](../weyl-displacement-operators-and-phase-space-commutation.md)

## Proof depends on

- [Exact two-dimensional dark code space of two-photon dissipation](../driven-dissipative-and-kerr-cat-qubits/two-photon-dissipation-dark-code-space.md)
- [Second-order adiabatic elimination for open quantum systems](../../../quantum-operations/open-quantum-systems-and-lindblad-dynamics/adiabatic-elimination-for-open-quantum-systems.md)
- [Exponential bit-flip suppression and noise bias in stabilized cat qubits](../driven-dissipative-and-kerr-cat-qubits/exponential-bit-flip-suppression-in-stabilized-cat-qubits.md)

## Sources

- J. Guillaud and M. Mirrahimi, *Repetition cat qubits for fault-tolerant quantum computation*, Phys. Rev. X 9 (2019), 041053, Section IV.D and Table II. [https://doi.org/10.1103/PhysRevX.9.041053](https://doi.org/10.1103/PhysRevX.9.041053)
- C. Chamberland et al., *Building a Fault-Tolerant Quantum Computer Using Concatenated Cat Codes*, PRX Quantum 3 (2022), 010329, Section III.B, Eq. (26). [https://doi.org/10.1103/PRXQuantum.3.010329](https://doi.org/10.1103/PRXQuantum.3.010329)
- S. Puri et al., *Bias-preserving gates with stabilized cat qubits*, Sci. Adv. 6 (2020), eaay5901, Results. [https://doi.org/10.1126/sciadv.aay5901](https://doi.org/10.1126/sciadv.aay5901)
