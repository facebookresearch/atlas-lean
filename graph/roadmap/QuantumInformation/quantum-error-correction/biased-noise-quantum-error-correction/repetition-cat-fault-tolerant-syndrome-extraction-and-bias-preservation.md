# Fault-tolerant bias-preserving syndrome extraction in repetition-cat codes

Measuring the $X_j X_{j+1}$ checks of a distance-$d$ repetition-cat code using ancilla cat qubits prepared in $|+_L\rangle$, bias-preserving $\mathrm{CNOT}$ gates controlled by the ancilla, and $X$-basis parity readout preserves noise bias through the entire circuit and uses $2d - 1$ cat qubits.

Consider a distance-$d$ ($d \ge 3$ odd) phase-flip repetition code $\mathcal{R}_d^Z$ on $d$ data cat qubits paired with $d - 1$ ancilla cat qubits, one per stabilizer $S_j = X_j X_{j+1}$ ($1 \le j \le d - 1$).

**(Guillaud–Mirrahimi 2019, Section V A.)** Each round of syndrome extraction executes: (i) prepare each ancilla $a_j$ in $|+_L\rangle$; (ii) apply two bias-preserving $\mathrm{CNOT}$ gates $\mathrm{CNOT}_{a_j \to j}$ and $\mathrm{CNOT}_{a_j \to j+1}$ controlled on ancilla $a_j$ and targeting data qubits $j$ and $j + 1$; (iii) measure each ancilla $a_j$ in the $X$-basis. To tolerate measurement errors, syndrome extraction is repeated $r$ times and decoded optimally.

**Exact stabilizer measurement and zero $Z$-hook error propagation.** Conjugating $X_{a_j}$ by $\mathrm{CNOT}_{a_j \to j+1}\mathrm{CNOT}_{a_j \to j}$ gives $X_{a_j} X_j X_{j+1}$, so measuring $X_{a_j}$ projects onto the $S_j = X_j X_{j+1}$ eigenspace. Because $\mathrm{CNOT}_{a_j \to j}$ maps $Z_{a_j} \mapsto Z_{a_j}$ and $Z_j \mapsto Z_{a_j} Z_j$, a phase-flip error $Z_{a_j}$ on the ancilla never propagates onto data qubits (it only flips the classical syndrome bit $m_j$), whereas a data phase-flip $Z_j$ stays on qubit $j$ and propagates to $Z_{a_j}$ (detection) without inducing $X$-errors on any qubit.

## Depends on

- [Logical error rate and bit-flip floor of the repetition-cat code](logical-error-rate-and-bit-flip-floor-of-repetition-cat-code.md)
- [Fault-tolerant gate gadget](../fault-tolerance-and-threshold/fault-tolerant-gate-gadget.md)
- [Flag-qubit fault-tolerant syndrome extraction](../decoding-and-thresholds-for-surface-and-ldpc-codes/flag-qubit-fault-tolerant-syndrome-extraction.md)

## Proof depends on

- [Logical error rate and bit-flip floor of the repetition-cat code](logical-error-rate-and-bit-flip-floor-of-repetition-cat-code.md)
- [Local stochastic error model](../fault-tolerance-and-threshold/local-stochastic-error-model.md)

## Sources

- J. Guillaud and M. Mirrahimi, *Repetition cat qubits for fault-tolerant quantum computation*, Phys. Rev. X 9 (2019), 041053, Section V A. [https://doi.org/10.1103/PhysRevX.9.041053](https://doi.org/10.1103/PhysRevX.9.041053)
