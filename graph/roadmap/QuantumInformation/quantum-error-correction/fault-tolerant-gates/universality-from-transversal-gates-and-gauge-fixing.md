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

## Depends on

- [Subsystem code](../subsystem-codes/subsystem-code.md)
- [Transversal gate](transversal-gate.md)
- [The fifteen-qubit quantum Reed–Muller code](../small-stabilizer-codes/fifteen-qubit-quantum-reed-muller-code.md)

## Proof depends on

- [Transversal CCZ on a triorthogonal code with one encoded qubit](transversal-ccz-on-a-triorthogonal-code-with-one-encoded-qubit.md)
- [Logical Hadamard by transversal Hadamard and error correction](logical-hadamard-by-transversal-hadamard-and-error-correction.md)
- [The Eastin–Knill theorem](eastin-knill-theorem.md)

## Expansion

- Define the controlled-controlled-$Z$ gate by $CCZ|a,b,c\rangle = (-1)^{abc}|a,b,c\rangle$ for bits $a,b,c$ (Paetznick and Reichardt, 2013, introduction).
- Define the gauge group of the $[[15,1,3]]$ code as a subsystem code of the $[[15,7,3]]$ Hamming code (Paetznick and Reichardt, 2013, introduction).
- Prove that measurement of gauge-qubit logical $Z$ operators admits fault-tolerant implementation (Paetznick and Reichardt, 2013, introduction, citing Shor and Steane).
- Prove that {H, CCZ} is computationally universal (used without proof in Paetznick and Reichardt, 2013, introduction, citing Shi and Aharonov).

## Related topics

- [The Eastin–Knill theorem](eastin-knill-theorem.md): the no-go theorem that gauge fixing escapes

## Sources

- A. Paetznick and B. W. Reichardt, *Universal fault-tolerant quantum computation with only transversal gates and error correction*, Phys. Rev. Lett. 111 (2013), 090505, arXiv:1304.3709, abstract and the main text (the paragraphs on triorthogonal codes and the transversal CCZ claim, and on the universal gate set from transversal CCZ, transversal Hadamard and error correction).
