# Repeat-until-success (RUS) and fallback single-qubit quantum circuits

A repeat-until-success (RUS) or fallback single-qubit circuit uses ancilla qubits, exact Clifford+$T$ gates, and mid-circuit measurement to apply a desired rotation $U$ upon a heralded success outcome and a known reversible recovery operation upon failure.

Let $\mathcal{G}$ be a fault-tolerant universal gate set (typically Clifford+$T$) augmented with clean ancilla preparation $|0\rangle$ and Pauli-basis measurement.

1. **Repeat-until-success (RUS) circuit:** A unitary $W$ acting on $1$ data qubit and $a \ge 1$ ancilla qubits initialized to $|0\rangle^{\otimes a}$ such that measuring the ancillas yields a heralded outcome $s \in \{0, 1\}^a$ with probability $p_{\mathrm{succ}} > 0$ independent of the data state $|\psi\rangle$:
   - On **success** ($s = 0^a$), the data qubit evolves to $U|\psi\rangle$ for the target unitary $U \in \mathrm{SU}(2)$.
   - On **failure** ($s \neq 0^a$), the data qubit evolves to a known Clifford recovery gate $C_s|\psi\rangle$, so applying $C_s^\dagger$ restores $|\psi\rangle$ and the protocol repeats until success.
2. **Fallback (projective-rotation) circuit:** A single-shot ancilla-assisted circuit implementing a projective measurement whose success branch applies the target rotation $R_z(\theta)$ directly and whose failure branch (occurring with small probability $p_{\mathrm{fail}}$) applies a known deterministic rotation $R_z(\theta_{\mathrm{fail}})$, which is corrected by a single deterministic fallback synthesis of $R_z(\theta - \theta_{\mathrm{fail}})$.

Because RUS and fallback circuits allow non-unitary post-selected amplitudes with denominators of lower $T$-depth, they surpass the lower bound $3\log_2(1/\varepsilon)$ of purely unitary ancilla-free Clifford+$T$ synthesis.

## Depends on

- [Kliuchnikov-Maslov-Mosca: exact synthesis of single-qubit Clifford+T unitaries](../exact-synthesis-of-clifford-t-unitaries.md)
- [Ross-Selinger: optimal Clifford+T approximation of z-rotations](../optimal-clifford-t-approximation-of-z-rotations.md)

## Proof depends on

None.

## Sources

- A. Paetznick and K. M. Svore, "Repeat-until-success: non-deterministic decomposition of single-qubit unitaries", *Quantum Information & Computation* **14** (2014), 1277–1301, [doi:10.26421/QIC14.15-16-2](https://doi.org/10.26421/QIC14.15-16-2).
- A. Bocharov, M. Roetteler, and K. M. Svore, "Efficient synthesis of probabilistic quantum circuits with fallback", *Physical Review A* **91** (2015), 052317, [doi:10.1103/PhysRevA.91.052317](https://doi.org/10.1103/PhysRevA.91.052317), Section II.
