# Bias-preserving cat state preparation, measurement, and $X$ gate

Alongside $Z(\theta)$, $\mathrm{CNOT}$, and $\mathrm{CCX}$, stabilized cat qubits support bias-preserving $|+_L\rangle$ preparation, $X$-basis parity and $Z$-basis readout, and a topological $\pi$-rotation $X = e^{i\pi a^\dagger a}$, supplying all bias-preserving primitives for repetition-cat fault tolerance.

Let $\mathcal{C}_\alpha = \operatorname{span}\{|\mathcal{C}_\alpha^+\rangle, |\mathcal{C}_\alpha^-\rangle\}$ ($\alpha > 0$) be a two-photon-stabilized cat qubit with computational basis $|0_L\rangle \approx |\alpha\rangle$, $|1_L\rangle \approx |-\alpha\rangle$ and Hadamard basis $|+_L\rangle = |\mathcal{C}_\alpha^+\rangle$, $|-_L\rangle = |\mathcal{C}_\alpha^-\rangle$.

**(Theorem, Guillaud–Mirrahimi 2019, Sections IV.A–IV.C and V.E; Chamberland et al. 2022, Section III.)** Each of the following single-mode operations is physically bias-preserving (keeping bit-flip errors exponentially suppressed in $|\alpha|^2$):

**(1) Topological $X$ gate.** Adiabatically rotating the stabilization phase $\alpha(t) = e^{i\theta(t)}\alpha$ ($\theta(t) = \pi t / T$, $\theta : 0 \to \pi$) under $\mathcal{L}_2(t) = \kappa_2 \mathcal{D}[a^2 - \alpha(t)^2]$ with feedforward Hamiltonian $H_X(t) = -\dot{\theta}(t) a^\dagger a$ transports $|\pm\alpha\rangle \mapsto |\pm e^{i\theta(t)}\alpha\rangle$ and implements $\bar{X} = e^{i\pi a^\dagger a}$ (since $e^{i\pi a^\dagger a}|\pm\alpha\rangle = |\mp\alpha\rangle$ and $e^{i\pi a^\dagger a}|\mathcal{C}_\alpha^\pm\rangle = \pm|\mathcal{C}_\alpha^\pm\rangle$), preserving separation $2\alpha$ at all $t \in [0, T]$ (Guillaud–Mirrahimi 2019, Section IV.C).

**(2) Bias-preserving preparations and measurements.**

- *Preparation of $|+_L\rangle$:* Initializing the oscillator in the Fock vacuum $|0\rangle$ (even parity, $\Pi|0\rangle = +|0\rangle$) and turning on $\mathcal{L}_2 = \kappa_2 \mathcal{D}[a^2 - \alpha^2]$ converges deterministically to $|\mathcal{C}_\alpha^+\rangle = |+_L\rangle$ by photon-number parity conservation and asymptotic convergence to $\mathcal{S}(\mathcal{C}_\alpha)$ (Guillaud–Mirrahimi 2019, Section IV.A).
- *$X$-basis measurement:* Measuring photon-number parity $\Pi = e^{i\pi a^\dagger a}$ distinguishes $|\mathcal{C}_\alpha^+\rangle$ ($+1$) from $|\mathcal{C}_\alpha^-\rangle$ ($-1$) (Guillaud–Mirrahimi 2019, Section IV.B).
- *$Z$-basis measurement:* A $Z$-basis readout through the ATS-mediated coupling between the storage mode and its buffer achieves measurement error rates that improve exponentially as $|\alpha|^2$ increases (Chamberland et al. 2022, Section III).

**(3) Universal fault-tolerant gate set without a physical cat Hadamard.** Together with $Z(\theta)$, $\mathrm{CNOT}$, $\mathrm{CCX}$, and the logical Hadamard built from these operations at the repetition-cat level (Guillaud–Mirrahimi 2019, Section V.E, Fig. 9), which needs no magic states, the bias-preserving native primitives $\{|+_L\rangle, M_X, M_Z, X, Z(\theta), \mathrm{CNOT}, \mathrm{CCX}\}$ suffice for universal fault-tolerant quantum computation without ever executing a direct non-bias-preserving single-mode Hadamard gate.

## Proof sketch

Because $|0\rangle\langle 0|$ lies in the generator domain of $\mathcal{L}_2$ and satisfies $\operatorname{Tr}(\Pi_+ |0\rangle\langle 0|) = 1$, global convergence to the steady-state Bloch ball $\mathcal{S}(\mathcal{C}_\alpha)$ together with parity conservation $[a^2 - \alpha^2, \Pi] = 0$ forces $\mathcal{E}_t(|0\rangle\langle 0|) \to |\mathcal{C}_\alpha^+\rangle\langle\mathcal{C}_\alpha^+|$ in trace norm. Along the $X$-gate path $U_X(t) = e^{i\theta(t)\hat{n}}$, conjugation yields $e^{i\theta(t)\hat{n}} a e^{-i\theta(t)\hat{n}} = e^{-i\theta(t)} a$, so single-photon loss commutes with the rotation up to a scalar phase throughout $[0, T]$ and acquires a minus sign ($-a$) at the endpoint $\theta(T) = \pi$, where $e^{i\pi \hat{n}}|\alpha\rangle = |-\alpha\rangle$.

## Depends on

- [Zeno and adiabatic $Z(\theta)$ rotation on stabilized cat qubits](zeno-and-adiabatic-z-rotation-on-cat-qubits.md)
- [Topological bias-preserving CNOT gate on cat qubits and continuous-variable bypass](topological-bias-preserving-cnot-on-cat-qubits.md)
- [Bias-preserving topological Toffoli gate on cat qubits](bias-preserving-toffoli-gate-on-cat-qubits.md)

## Proof depends on

- [Exact two-dimensional dark code space of two-photon dissipation](../driven-dissipative-and-kerr-cat-qubits/two-photon-dissipation-dark-code-space.md)
- [Steady-state Bloch-ball manifold and conserved invariants of two-photon dissipation](../driven-dissipative-and-kerr-cat-qubits/steady-state-bloch-sphere-manifold-and-conserved-invariants.md)
- [Zeno and adiabatic $Z(\theta)$ rotation on stabilized cat qubits](zeno-and-adiabatic-z-rotation-on-cat-qubits.md)
- [Topological bias-preserving CNOT gate on cat qubits and continuous-variable bypass](topological-bias-preserving-cnot-on-cat-qubits.md)

## Sources

- J. Guillaud and M. Mirrahimi, *Repetition cat qubits for fault-tolerant quantum computation*, Phys. Rev. X 9 (2019), 041053, Sections IV.A–IV.C and Section V.E, Fig. 9. [https://doi.org/10.1103/PhysRevX.9.041053](https://doi.org/10.1103/PhysRevX.9.041053)
- C. Chamberland et al., *Building a Fault-Tolerant Quantum Computer Using Concatenated Cat Codes*, PRX Quantum 3 (2022), 010329, Section III. [https://doi.org/10.1103/PRXQuantum.3.010329](https://doi.org/10.1103/PRXQuantum.3.010329)
