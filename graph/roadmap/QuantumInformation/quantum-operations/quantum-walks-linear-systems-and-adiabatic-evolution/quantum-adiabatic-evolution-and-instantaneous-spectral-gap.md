# Quantum adiabatic evolution and instantaneous spectral gap

Given a smooth path of finite-dimensional Hermitian Hamiltonians $H(s)$ ($s \in [0, 1]$) and total run time $T > 0$, adiabatic quantum evolution solves $i \frac{d}{ds}|\psi_T(s)\rangle = T H(s)|\psi_T(s)\rangle$ from the initial ground state $|\phi_0(0)\rangle$, with evolution governed by the instantaneous spectral gap $\Delta(s) = E_1(s) - E_0(s)$.

Let $\mathcal{H}$ be a finite-dimensional complex Hilbert space of dimension $d \ge 2$, and let $H : [0, 1] \to \mathcal{L}(\mathcal{H})$ be a $C^2$ family of Hermitian operators (for example, the linear interpolation $H(s) = (1 - s) H_0 + s H_1$ between an easily prepared initial Hamiltonian $H_0$ and a problem Hamiltonian $H_1$).

**(1)** For each $s \in [0, 1]$, let $E_0(s)$ be the smallest eigenvalue of $H(s)$ and $P_0(s)$ be the orthogonal projector onto the ground-state eigenspace $\ker(H(s) - E_0(s)I)$. When $E_0(s)$ is isolated from the rest of the spectrum $\sigma(H(s)) \setminus \{E_0(s)\}$, the *instantaneous spectral gap* is

$$
\Delta(s) = \min\bigl(\sigma(H(s)) \setminus \{E_0(s)\}\bigr) - E_0(s) > 0,
$$

and the *minimum spectral gap* along the path is $\Delta_{\min} = \min_{s \in [0, 1]} \Delta(s) > 0$.

**(2)** For total evolution time $T > 0$, the *rescaled Schrödinger adiabatic evolution* $|\psi_T(s)\rangle$ ($s \in [0, 1]$) is the unique solution of the initial-value problem

$$
i \frac{d}{ds} |\psi_T(s)\rangle = T H(s)\, |\psi_T(s)\rangle, \qquad |\psi_T(0)\rangle \in \operatorname{ran}(P_0(0)), \quad \||\psi_T(0)\rangle\| = 1.
$$

The *adiabatic error* at the endpoint $s = 1$ is $\|(I - P_0(1))|\psi_T(1)\rangle\| = \sqrt{1 - \|P_0(1)|\psi_T(1)\rangle\|^2}$.

## Depends on

- [Time evolution by a Hermitian Hamiltonian is unitary](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/unitary-time-evolution.md)

## Proof depends on

None.

## Sources

- S. Jansen, M.-B. Ruskai and R. Seiler, *Bounds for the adiabatic approximation with applications to quantum computation*, J. Math. Phys. 48 (2007), 102111, Sections I and II. <https://doi.org/10.1063/1.2798382>
- E. Farhi, J. Goldstone, S. Gutmann and M. Sipser, *Quantum computation by adiabatic evolution*, MIT-CTP-2936 (2000), restated in J. Roland and N. J. Cerf, *Quantum search by local adiabatic evolution*, Phys. Rev. A 65 (2002), 042308, Section II. <https://doi.org/10.1103/PhysRevA.65.042308>
