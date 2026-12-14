# Logical Hadamard by transversal Hadamard and error correction

Let $G$ be an $m\times n$ binary triorthogonal matrix with exactly one odd-weight row $f_\star$, and consider
the one-encoded-qubit stabilizer code and encoded basis states of
[Transversal CCZ on a triorthogonal code with one encoded qubit](transversal-ccz-on-a-triorthogonal-code-with-one-encoded-qubit.md).
Use its notation $\mathcal{G}_0$, $G^\perp$, $X(v)$ and $Z(v)$.
Let $H=\frac{1}{\sqrt{2}}\begin{pmatrix}1&1\\1&-1\end{pmatrix}$ be the [Hadamard gate](../clifford-group/hadamard-at.md), and set
$|\overline{+}\rangle=\frac{1}{\sqrt{2}}(|\overline0\rangle+|\overline1\rangle)$.
The inclusion $\mathcal{G}_0\subseteq G^\perp$ holds. Transversal $H^{\otimes n}$ exchanges the logical Pauli
operators $X(f_\star)$ and $Z(f_\star)$ and swaps the $X(v)$ and $Z(v)$ stabilizers for $v\in\mathcal{G}_0$.
The $Z(w)$ stabilizers for $w\in G^\perp\setminus\mathcal{G}_0$ are restored by the following [Steane
$X$ error-correction](../fault-tolerance-and-threshold/steane-error-correction.md) procedure: apply transversal [controlled-NOT (CNOT)](../../quantum-operations/finite-unitary-quantum-circuits/cnot.md) from the data block to an encoded
$|\overline{+}\rangle$ ancilla block, measure the ancilla qubits in the $Z$ basis, and apply the resulting
Pauli $X$ corrections to the data to restore the stabilizer group. Transversal Hadamard followed by this procedure
implements logical Hadamard fault-tolerantly.

Let $d_Z$ be the code's distance against $Z$ errors, determined by the $X$ stabilizers of $\mathcal{G}_0$, and let
$d_X$ be its distance against $X$ errors, determined by the $Z$ stabilizers of $G^\perp$.
Set $d=\min(d_Z,d_X)$, the code distance. These distances satisfy $d_Z\leq d_X$.
For every nonnegative integer $k$ with $k<d/2$, $k$ gate failures in the construction can lead to a data error
of weight at most $k$. An $X$ error of weight less than $d/2$ can be corrected using the $Z$ stabilizers
of $\mathcal{G}_0$, with the $Z$ stabilizers of $G^\perp\setminus\mathcal{G}_0$ restored separately.

## Depends on

- [Transversal CCZ on a triorthogonal code with one encoded qubit](transversal-ccz-on-a-triorthogonal-code-with-one-encoded-qubit.md)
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
- Paetznick and Reichardt, “Toffoli construction”: exchange of logical Pauli operators and common stabilizers, restoration of the additional $Z$ stabilizers, and the distance comparison and fault-tolerance argument.
- Paetznick and Reichardt, “Toffoli construction”: Steane's encoded-ancilla error-correction procedure and its fault-tolerant measurement construction, cited to Steane's 1996 and 2004 works.

## Expansion

Prove Steane's cited encoded-ancilla error-correction and fault-tolerant measurement
constructions, including the ancilla preparation used by the procedure. Prove the source's logical-operator,
stabilizer-restoration and distance-comparison steps, together with the construction dependencies
of the linked single-encoded-qubit code.

## Sources

- A. Paetznick and B. W. Reichardt, *Universal fault-tolerant quantum computation with only transversal gates and error correction*, Phys. Rev. Lett. 111 (2013), 090505, doi:10.1103/PhysRevLett.111.090505, section “Toffoli construction”.
