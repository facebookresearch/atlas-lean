# Universality from transversal gates and gauge fixing

There is a quantum code family with fault-tolerant implementations of a gate set universal for quantum computation that
use only transversal gates and fault-tolerant error correction, with no distilled resource states. Paetznick and Reichardt show that triorthogonal
stabilizer codes, such as the $[[15, 1, 3]]$ code obtained from the shortened Reed–Muller codes, admit a transversal
controlled-controlled-$Z$ gate; viewing such a code as a [subsystem code](../subsystem-codes/subsystem-code.md), the
transversal Hadamard maps it to a code with the roles of $X$ and $Z$ gauge operators exchanged, and fault-tolerant error
correction that measures and fixes the gauge qubits returns the state to the original code. Together, transversal CCZ,
transversal Hadamard and gauge-fixing error correction implement the logical gates $H$ and CCZ fault-tolerantly. These are
universal in the computational sense, through the real-amplitude encoding (one extra qubit holds the real and imaginary
parts, so circuits of real gates simulate arbitrary circuits, as in Shi's result that Paetznick and Reichardt cite), but not
dense in the unitary group of the original register: their products are real matrices, which even up to a global phase
cannot approximate $\operatorname{diag}(1, i) \otimes I$. The scheme escapes the
[Eastin–Knill theorem](eastin-knill-theorem.md) because the gauge-fixing step is not a unitary product operator.

## Expansion

The neighboring pages state the single-encoded-qubit transversal CCZ result and the logical Hadamard construction
with stabilizer restoration and fault tolerance. Their unresolved proof dependencies remain part of this expansion.

- Supply proof-result coverage for the triorthogonal-code construction and logical Pauli identification attributed to Bravyi and Haah in “Stabilizer codes based on triorthogonal matrices”.
- Supply the subsystem-code construction, gauge group and gauge fixing relating the $[[15,7,3]]$ Hamming code with six gauge qubits to the $[[15,1,3]]$ code; the source cites Knill for the latter construction. Account for the original statement's shortened Reed–Muller description.
- Supply proof-result coverage for the fault-tolerant stabilizer and gauge-operator measurements and error-correction constructions cited to Steane and Shor in the introduction and “Toffoli construction”, including the dependencies of the neighboring Hadamard page.
- Supply the computational universality of $H$ and CCZ cited to Shi and Aharonov in the introduction, including the real-amplitude simulation with one extra qubit used in the statement. The universal-gate-set definition does not prove this result.
- Establish the statement's failure of density in the original register's unitary group, including the inability to approximate $\operatorname{diag}(1,i)\otimes I$ up to global phase. This claim has no source in the cited passages and is distinct from computational universality.
- Account for the gauge-fixing construction and the hypotheses of the Eastin–Knill theorem used by the final sentence.

## Depends on

- [Subsystem code](../subsystem-codes/subsystem-code.md)
- [Transversal gate](transversal-gate.md)
- [The fifteen-qubit quantum Reed–Muller code](../small-stabilizer-codes/fifteen-qubit-quantum-reed-muller-code.md)
- [Triorthogonal matrices and Bravyi–Haah magic-state distillation codes](../decoding-and-thresholds-for-surface-and-ldpc-codes/triorthogonal-matrices-and-bravyi-haah-distillation-codes.md)
- [The Pauli group on $n$ qubits](../stabilizer-formalism/pauli-group-on-n-qubits.md)
- [Logical Pauli operators of a stabilizer code](../stabilizer-formalism/logical-pauli-operators-of-a-stabilizer-code.md)
- [Transversal CNOT and CSS codes](transversal-cnot-and-css-codes.md)
- [Distance of a CSS code](../css-codes/distance-of-a-css-code.md)
- [Fault-tolerant error-correction gadget](../fault-tolerance-and-threshold/fault-tolerant-error-correction-gadget.md)
- [Universal gate set](../universal-gate-sets/universal-gate-set.md)
- [The Eastin–Knill theorem](eastin-knill-theorem.md)
- [Transversal CCZ on a triorthogonal code with one encoded qubit](transversal-ccz-on-a-triorthogonal-code-with-one-encoded-qubit.md)
- [Logical Hadamard by transversal Hadamard and error correction](logical-hadamard-by-transversal-hadamard-and-error-correction.md)

## Proof depends on

- [Transversal CCZ on a triorthogonal code with one encoded qubit](transversal-ccz-on-a-triorthogonal-code-with-one-encoded-qubit.md)
- [Logical Hadamard by transversal Hadamard and error correction](logical-hadamard-by-transversal-hadamard-and-error-correction.md)
- [The Eastin–Knill theorem](eastin-knill-theorem.md)
- Paetznick and Reichardt, introduction and “Stabilizer codes based on triorthogonal matrices”: the Hamming-code gauge-qubit example and the cited $[[15,1,3]]$ code construction.
- Paetznick and Reichardt, introduction and “Toffoli construction”: the fault-tolerant stabilizer and gauge-operator measurements cited to Steane and Shor.
- Paetznick and Reichardt, introduction: the computational universality of $H$ and CCZ cited to Shi and Aharonov; the real-amplitude simulation requires proof-result coverage.
- The non-density and global-phase approximation obstruction in the statement require a source and proof-result page.

## Related topics

- [The Eastin–Knill theorem](eastin-knill-theorem.md): the no-go theorem that gauge fixing escapes

## Sources

- A. Paetznick and B. W. Reichardt, *Universal fault-tolerant quantum computation with only transversal gates and error correction*, Phys. Rev. Lett. 111 (2013), 090505, arXiv:1304.3709, abstract and the main text (the paragraphs on triorthogonal codes and the transversal CCZ claim, and on the universal gate set from transversal CCZ, transversal Hadamard and error correction).
