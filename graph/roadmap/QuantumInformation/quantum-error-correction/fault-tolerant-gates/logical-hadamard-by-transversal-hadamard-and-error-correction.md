# Logical Hadamard by transversal Hadamard and error correction

Let $G$ be an $m\times n$ binary triorthogonal matrix with exactly one odd-weight row $f_\star$.
Let $H=\frac{1}{\sqrt{2}}\begin{pmatrix}1&1\\1&-1\end{pmatrix}$ be the [Hadamard gate](../clifford-group/hadamard-at.md), and set
$|\overline{+}\rangle=\frac{1}{\sqrt{2}}(|\overline0\rangle+|\overline1\rangle)$.
Consider the following [Steane $X$ error-correction](../fault-tolerance-and-threshold/steane-error-correction.md) procedure: apply transversal [controlled-NOT (CNOT)](../../quantum-operations/finite-unitary-quantum-circuits/cnot.md) from the data block to an encoded
$|\overline{+}\rangle$ ancilla block, measure the ancilla qubits in the $Z$ basis, and apply the resulting
Pauli $X$ corrections to the data. Transversal Hadamard followed by this procedure
implements logical Hadamard fault-tolerantly.

Let $d_Z$ be the code's distance against $Z$ errors, determined by the $X$ stabilizers of $\mathcal{G}_0$, and let
$d_X$ be its distance against $X$ errors, determined by the $Z$ stabilizers of $G^\perp$.
Set $d=\min(d_Z,d_X)$, the code distance.

## Depends on

- [Triorthogonal matrices and Bravyi–Haah magic-state distillation codes](../decoding-and-thresholds-for-surface-and-ldpc-codes/triorthogonal-matrices-and-bravyi-haah-distillation-codes.md)
- [Transversal gate](transversal-gate.md)
- [The Pauli group on $n$ qubits](../stabilizer-formalism/pauli-group-on-n-qubits.md)
- [Logical Pauli operators of a stabilizer code](../stabilizer-formalism/logical-pauli-operators-of-a-stabilizer-code.md)
- [Transversal CNOT and CSS codes](transversal-cnot-and-css-codes.md)
- [Distance of a CSS code](../css-codes/distance-of-a-css-code.md)
- [Fault-tolerant error-correction gadget](../fault-tolerance-and-threshold/fault-tolerant-error-correction-gadget.md)
- [Hadamard gate on qubit `j`](../clifford-group/hadamard-at.md)
- [Steane error correction](../fault-tolerance-and-threshold/steane-error-correction.md)
- [Cnot](../../quantum-operations/finite-unitary-quantum-circuits/cnot.md)

## Proof depends on

- [Transversal CCZ on a triorthogonal code with one encoded qubit](transversal-ccz-on-a-triorthogonal-code-with-one-encoded-qubit.md)
- [Logical Pauli operators of a stabilizer code](../stabilizer-formalism/logical-pauli-operators-of-a-stabilizer-code.md)
- [Transversal CNOT and CSS codes](transversal-cnot-and-css-codes.md)
- [Distance of a CSS code](../css-codes/distance-of-a-css-code.md)
- [Fault-tolerant error-correction gadget](../fault-tolerance-and-threshold/fault-tolerant-error-correction-gadget.md)

## Expansion

1. Define $\mathcal{G}_0$ as the linear span of even-weight rows of $G$ ('Toffoli construction').
2. Define $\mathcal{G}_1$ as the coset $\{f_\star + g : g \in \mathcal{G}_0\}$ ('Toffoli construction').
3. Define the one-encoded-qubit stabilizer code with $X$ stabilizers from even-weight rows and $Z$ stabilizers from $G^\perp$ ('Stabilizer codes based on triorthogonal matrices', citing Bravyi and Haah).
4. Define the encoded basis states $|\overline{a}\rangle$ as uniform superpositions over $\mathcal{G}_a$ for $a \in \{0,1\}$ ('Toffoli construction').
5. Prove that $\mathcal{G}_0 \subseteq G^\perp$ ('Toffoli construction').
6. Prove that $d_Z \le d_X$ ('Toffoli construction').
7. Prove that Steane X error correction with an encoded |+⟩ ancilla is fault tolerant for this code ('Toffoli construction', citing Steane 1996 and 2004).

## Sources

- A. Paetznick and B. W. Reichardt, *Universal fault-tolerant quantum computation with only transversal gates and error correction*, Phys. Rev. Lett. 111 (2013), 090505, doi:10.1103/PhysRevLett.111.090505, section “Toffoli construction”.
