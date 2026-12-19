# The Clifford group on $n$ qubits

The $n$-qubit Clifford group is the group of unitaries $U$ on $(\mathbb{C}^2)^{\otimes n}$ that map the
[Pauli group](../../../../QuantumInformation/quantum-error-correction/stabilizer-formalism/pauli-group-on-n-qubits.md) to itself under conjugation,

$$\mathcal{C}_n = \{\, U : U \mathcal{P}_n U^* = \mathcal{P}_n \,\}.$$

Here the basis of $(\mathbb{C}^2)^{\otimes n}$ is indexed by bit strings, including the unique string for $n = 0$.

## Remarks

- A unitary lies in $\mathcal{C}_n$ exactly when conjugation by it maps each Pauli matrix into the Pauli group ([Clifford membership by forward conjugation](../../../../InformationTheory/not-yet-classified/part-02/clifford-group/mem-clifford-group-iff.md)).
- $\mathcal{C}_n$ contains every scalar unitary $e^{i\theta} I$ ([Scalar inclusion in the Clifford group](../../../../InformationTheory/not-yet-classified/part-02/clifford-group/scalar-phase-hom.md)) and every Pauli matrix ([Every Pauli matrix is Clifford](../../../../InformationTheory/not-yet-classified/part-02/clifford-group/pauli-mem-clifford-group.md)).
- The *projective Clifford group* is the quotient $\mathcal{C}_n / U(1)$ by the scalars ([Projective Clifford group](../../../../InformationTheory/not-yet-classified/part-02/clifford-group/projective-clifford.md)); two Clifford unitaries have the same class exactly when one is a unit-modulus scalar multiple of the other ([Equality modulo phase](../../../../InformationTheory/not-yet-classified/part-02/clifford-group/projective-eq-iff.md)).

## Related topics

- [Conjugation of Pauli operators by $H$, $S$ and CNOT](../../../../QuantumInformation/quantum-error-correction/clifford-group/conjugation-of-pauli-operators-by-h-s-and-cnot.md): $H$, $S$ and CNOT lie in the Clifford group.

## Sources

- D. Gottesman, *Stabilizer codes and quantum error correction*, PhD thesis, California Institute of Technology (1997), arXiv:quant-ph/9705052v1, Section 5.3 (the normalizer of the Pauli group).
- D. Gottesman, *An introduction to quantum error correction and fault-tolerant quantum computation*, Proceedings of Symposia in Applied Mathematics 68 (2010), arXiv:0904.2557v1, Section 3.5, p. 16: "(63) $\mathcal{C}_n = \{U \in U(2^n) \mid U P U^\dagger \in \mathcal{P}_n\ \forall P \in \mathcal{P}_n\}$. That is, the Clifford group is the normalizer of $\mathcal{P}_n$ in the unitary group $U(2^n)$."
- R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6, Section 20.2.
