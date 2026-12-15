# Logical Hadamard by transversal Hadamard and error correction

Let $G$ be an $m\times n$ binary triorthogonal matrix with exactly one odd-weight row $f_\star$.
Let $H=\frac{1}{\sqrt{2}}\begin{pmatrix}1&1\\1&-1\end{pmatrix}$ be the [Hadamard gate](../clifford-group/hadamard-at.md).
Consider the $n$-qubit code from $G$ with encoded basis states $|\overline a\rangle$, $a\in\{0,1\}$, and set
$|\overline{+}\rangle=\frac{1}{\sqrt{2}}(|\overline0\rangle+|\overline1\rangle)$.
Consider the following Steane $X$ error-correction procedure: apply [transversal](transversal-gate.md) [controlled-NOT (CNOT)](../../quantum-operations/finite-unitary-quantum-circuits/cnot.md) from the data block to an encoded
$|\overline{+}\rangle$ ancilla block, measure the ancilla qubits in the $Z$ basis, and apply the resulting
[Pauli](../stabilizer-formalism/pauli-group-on-n-qubits.md) $X$ corrections to the data. Transversal Hadamard followed by this procedure
is a [fault-tolerant gate gadget](../fault-tolerance-and-threshold/fault-tolerant-gate-gadget.md) for logical Hadamard.

## Depends on

- [Transversal gate](transversal-gate.md)
- [The Pauli group on $n$ qubits](../stabilizer-formalism/pauli-group-on-n-qubits.md)
- [Hadamard gate on qubit `j`](../clifford-group/hadamard-at.md)
- [Cnot](../../quantum-operations/finite-unitary-quantum-circuits/cnot.md)
- [Fault-tolerant gate gadget](../fault-tolerance-and-threshold/fault-tolerant-gate-gadget.md)

## Proof depends on

- [Logical Pauli operators of a stabilizer code](../stabilizer-formalism/logical-pauli-operators-of-a-stabilizer-code.md)
- [Transversal CNOT and CSS codes](transversal-cnot-and-css-codes.md)
- [Distance of a CSS code](../css-codes/distance-of-a-css-code.md)
- [Fault-tolerant error-correction gadget](../fault-tolerance-and-threshold/fault-tolerant-error-correction-gadget.md)

## Expansion

- Define a triorthogonal matrix: a binary matrix in which the entry-wise product of every two distinct rows, and of every three distinct rows, has even Hamming weight (Paetznick and Reichardt, 2013, section on stabilizer codes based on triorthogonal matrices).
- Define $\mathcal{G}_0$ as the linear span of even-weight rows of $G$ (Paetznick and Reichardt, 2013, section on the Toffoli construction).
- Define $\mathcal{G}_1$ as the coset $\{f_\star + g : g \in \mathcal{G}_0\}$ (Paetznick and Reichardt, 2013, section on the Toffoli construction).
- Define the one-encoded-qubit stabilizer code with $X$ stabilizers from even-weight rows and $Z$ stabilizers from $G^\perp$ (Paetznick and Reichardt, 2013, section on stabilizer codes based on triorthogonal matrices, citing Bravyi and Haah).
- Define the encoded basis states $|\overline{a}\rangle$ as uniform superpositions over $\mathcal{G}_a$ for $a \in \{0,1\}$ (Paetznick and Reichardt, 2013, section on the Toffoli construction).
- Prove that $\mathcal{G}_0 \subseteq G^\perp$ (Paetznick and Reichardt, 2013, section on the Toffoli construction).
- Define $d_Z$, the distance of the code against $Z$ errors, determined by the $X$ stabilizers of $\mathcal{G}_0$ (Paetznick and Reichardt, 2013, section on the Toffoli construction).
- Define $d_X$, the distance of the code against $X$ errors, determined by the $Z$ stabilizers of $G^\perp$ (Paetznick and Reichardt, 2013, section on the Toffoli construction).
- Prove that $d_Z \le d_X$ (Paetznick and Reichardt, 2013, section on the Toffoli construction).
- Prove that Steane $X$ error correction with an encoded $|\overline{+}\rangle$ ancilla is a [fault-tolerant error-correction gadget](../fault-tolerance-and-threshold/fault-tolerant-error-correction-gadget.md) for this code (used without proof in Paetznick and Reichardt, 2013, section on the Toffoli construction, citing Steane 1996 and 2004).

## Sources

- A. Paetznick and B. W. Reichardt, *Universal fault-tolerant quantum computation with only transversal gates and error correction*, Phys. Rev. Lett. 111 (2013), 090505, doi:10.1103/PhysRevLett.111.090505, section “Toffoli construction”.
