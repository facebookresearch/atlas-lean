# Fault-tolerant bias-preserving syndrome extraction in repetition-cat codes

Measuring the $X_j X_{j+1}$ checks of a length-$d$ (phase-distance-$d$) repetition-cat code using one ancilla cat qubit prepared in $|+\rangle_c$ per check, bias-preserving $\mathrm{CNOT}$ gates controlled on the ancilla, and $X$-basis parity readout preserves noise bias throughout syndrome extraction using $2d - 1$ cat qubits.

Consider a length-$d$ ($d \ge 3$ odd, phase-flip distance $d_Z = d$, quantum distance $1$) phase-flip repetition code $\mathcal{R}_d^Z$ on $d$ data cat qubits paired with $d - 1$ individual ancilla cat qubits (total $2d - 1$ cat qubits), one ancilla $a_j$ per check $S_j = X_j X_{j+1}$ ($1 \le j \le d - 1$).

**(Guillaud–Mirrahimi 2019, Sections V A–B and Figs. 5–6.)** Each syndrome-extraction cycle executes: (i) initialize each ancilla cat qubit $a_j$ in the single-mode even cat state $|+\rangle_c = |\mathcal{C}_\alpha^+\rangle$ (not an encoded repetition block $|+\rangle_L = |+\rangle_c^{\otimes d}$); (ii) apply two bias-preserving $\mathrm{CNOT}$ gates $\mathrm{CNOT}_{a_j \to j}$ and $\mathrm{CNOT}_{a_j \to j+1}$ controlled on ancilla $a_j$ and targeting data qubits $j$ and $j + 1$; (iii) measure each ancilla $a_j$ in the $X$-basis. To protect against measurement faults, the cycle is repeated $r$ times and decoded across space-time syndromes.

**Exact stabilizer measurement and zero $Z$-hook error propagation.** Conjugating $X_{a_j}$ by $\mathrm{CNOT}_{a_j \to j+1}\mathrm{CNOT}_{a_j \to j}$ yields $X_{a_j} X_j X_{j+1}$, so measuring $X_{a_j}$ projects onto the $S_j = X_j X_{j+1}$ eigenspace. Because $\mathrm{CNOT}_{a_j \to j}$ conjugates $Z_{a_j} \mapsto Z_{a_j}$ and $Z_j \mapsto Z_{a_j} Z_j$, a phase-flip error $Z_{a_j}$ on an ancilla never spreads onto data qubits (it flips only the classical outcome $m_j$), whereas a data phase-flip $Z_j$ stays on qubit $j$ and propagates to $Z_{a_j}$ (signaling the error) without creating $X$-errors on any qubit.

## Depends on

- [Phase-flip repetition code under biased Pauli noise](phase-flip-repetition-code-under-biased-noise.md)
- [Conjugation of Pauli operators by H, S, and CNOT](../clifford-group/conjugation-of-pauli-operators-by-h-s-and-cnot.md)
- [Fault-tolerant gate gadget](../fault-tolerance-and-threshold/fault-tolerant-gate-gadget.md)
- [Flag-qubit fault-tolerant syndrome extraction](../decoding-and-thresholds-for-surface-and-ldpc-codes/flag-qubit-fault-tolerant-syndrome-extraction.md)

## Proof depends on

- [Phase-flip repetition code under biased Pauli noise](phase-flip-repetition-code-under-biased-noise.md)
- [Conjugation of Pauli operators by H, S, and CNOT](../clifford-group/conjugation-of-pauli-operators-by-h-s-and-cnot.md)
- [Local stochastic error model](../fault-tolerance-and-threshold/local-stochastic-error-model.md)

## Sources

- J. Guillaud and M. Mirrahimi, *Repetition cat qubits for fault-tolerant quantum computation*, Phys. Rev. X 9 (2019), 041053, Sections V A–B, Figs. 5–6. [https://doi.org/10.1103/PhysRevX.9.041053](https://doi.org/10.1103/PhysRevX.9.041053)
