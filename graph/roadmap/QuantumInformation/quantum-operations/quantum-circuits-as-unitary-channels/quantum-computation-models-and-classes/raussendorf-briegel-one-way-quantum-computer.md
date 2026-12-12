# Raussendorf–Briegel: universality of measurement-based quantum computation on cluster states

Raussendorf and Briegel showed that adaptive single-qubit measurements on a two-dimensional cluster state, with classical feed-forward, simulate any quantum circuit with polynomial overhead, so the cluster state is a universal resource for quantum computation.

**Theorem (Raussendorf–Briegel, 2001; Raussendorf–Browne–Briegel, 2003).** Let $C$ be a quantum circuit on $n \ge 1$ qubits consisting of $g \ge 0$ gates, each either a CNOT between any two qubits or a one-qubit rotation $U \in SU(2)$ given by its Euler angles, applied to the input $|+\rangle^{\otimes n}$ and followed by a computational-basis measurement of all $n$ qubits. (A different known input $|\psi_{\mathrm{in}}\rangle = U_{\mathrm{in}} |+\rangle^{\otimes n}$ is handled by prepending a circuit for $U_{\mathrm{in}}$ to $C$.) Then there are a rectangular region $R$ of the square lattice with $|R| \le 24\, n (g + n)$ qubits, a designated set $O \subseteq R$ of $n$ output qubits, and a measurement pattern on $R \setminus O$ consisting of single-qubit measurements in the $Z$ basis or in bases $\{(|0\rangle \pm e^{i\varphi}|1\rangle)/\sqrt{2}\}$ of the $XY$ plane, performed in a fixed temporal order in which each angle $\varphi$ is fixed up to a sign determined by earlier outcomes, with the following property. Starting from the cluster state $|G_R\rangle = \prod_{\{a,b\}} CZ_{ab} |+\rangle^{\otimes R}$ (product over lattice edges inside $R$), after the pattern the qubits of $O$ are, up to a global phase, in the state $U_\Sigma\, C |+\rangle^{\otimes n}$, where $U_\Sigma$ is a Pauli operator computed classically from the outcomes. Consequently, measuring $O$ in the computational basis and flipping each output bit on which $U_\Sigma$ has an $X$ or $Y$ factor reproduces the output distribution of $C$ exactly.

## Expansion

Measuring a qubit of a one-dimensional cluster chain in the basis $\{(|0\rangle \pm e^{i\varphi}|1\rangle)/\sqrt{2}\}$ teleports the logical state to its neighbour while applying $H e^{-i\varphi Z/2}$ up to a Pauli byproduct, so a chain of five qubits realizes an arbitrary rotation from its Euler decomposition, and a $15$-qubit pattern realizes CNOT; $Z$-measurements delete unused lattice qubits, carving a circuit-shaped cluster out of the rectangle. Byproduct Paulis are propagated through later Clifford and rotation steps, which flips the signs of later angles and leaves a final Pauli $U_\Sigma$ on the output. Preparing the input section in $|+\rangle$ and entangling it with the rest is the same as preparing the cluster state of the whole region, because the cluster state is the unique joint $+1$ eigenvector of the correlation operators $K_a = X_a \prod_{b \sim a} Z_b$; that characterization is the existing linked graph-state result and is not restated here. Using CNOT gates that fit in a vertical slice of width $6$ regardless of the distance between control and target, each gate costs at most $24n$ lattice qubits and each readout one qubit, which gives the stated bound on $|R|$ (for $g = 0$ the region still has $n$ output qubits).

Key unstated prerequisites needed before this node is ready for formalization:

- One-bit teleportation through a cluster chain, the rotation and CNOT measurement patterns, and propagation of Pauli byproducts through Clifford and rotation gates.
- Composition of measurement patterns on subclusters and removal of qubits by $Z$-measurements.
- The universal gate set of CNOT and one-qubit rotations, and the Euler decomposition of single-qubit unitaries.

## Depends on

- [Graph state](../../../quantum-error-correction/stabilizer-formalism/graph-state.md)
- [Graph states are stabilizer states](../../../quantum-error-correction/stabilizer-formalism/graph-state-stabilizer.md)

## Proof depends on

- [Graph states are stabilizer states](../../../quantum-error-correction/stabilizer-formalism/graph-state-stabilizer.md)
- [Gate teleportation](../../../quantum-error-correction/fault-tolerant-gates/gate-teleportation.md)
- [Euler decomposition of single-qubit unitaries](../../../quantum-error-correction/universal-gate-sets/euler-decomposition-of-single-qubit-unitaries.md)

## Sources

- R. Raussendorf and H. J. Briegel, “A One-Way Quantum Computer”, *Physical Review Letters* 86(22) (2001), 5188–5191, [doi:10.1103/PhysRevLett.86.5188](https://doi.org/10.1103/PhysRevLett.86.5188) (main result of the letter).
- R. Raussendorf, D. E. Browne and H. J. Briegel, “Measurement-based quantum computation on cluster states”, *Physical Review A* 68(2) (2003), 022312, [doi:10.1103/PhysRevA.68.022312](https://doi.org/10.1103/PhysRevA.68.022312) (Section II B for the rotation and CNOT procedures, Section II D for composition, known input $|+\rangle^{\otimes n}$ and Scheme 2, Section II H, Eq. (140), for the resource bound).
