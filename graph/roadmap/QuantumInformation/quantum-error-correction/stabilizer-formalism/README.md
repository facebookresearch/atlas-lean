# Stabilizer formalism

A stabilizer code is the joint $+1$ eigenspace of an abelian group $S$ of Pauli operators with $-I \notin S$. Modulo phases,
Pauli operators are vectors of $\mathbb{F}_2^{2n}$, and two of them commute exactly when their symplectic product vanishes;
the normalizer of $S$, the operators that preserve the code, is then the symplectic complement of $S$. Measuring the
generators yields the error syndrome, which identifies errors up to the normalizer, and the normalizer modulo $S$ is the
group of logical Pauli operators on the $k$ encoded qubits. Generators can be put in a standard form from which an
encoding circuit is read off, and stabilizer codes correspond to self-orthogonal additive codes over $\mathrm{GF}(4)$
(Gottesman's thesis, Chapters 3–4; Preskill, Section 7.9). The correctability criterion, the dimension formula and the
definition of the Clifford group are on the pages linked under related topics.

- [Every matrix is a combination of Pauli operators](pauli-expansion-of-a-matrix.md)
- [The Pauli group on $n$ qubits](pauli-group-on-n-qubits.md)
- [Symplectic product of Pauli operators](symplectic-product-of-pauli-operators.md)
- [Pauli operators commute exactly when their symplectic product vanishes](pauli-operators-commute-iff-symplectic-product-vanishes.md)
- [The normalizer of a stabilizer group is its centralizer](normalizer-of-a-stabilizer-group-equals-its-centralizer.md)
- [Order of the normalizer of a stabilizer group](order-of-the-normalizer-of-a-stabilizer-group.md)
- [Error syndrome of a stabilizer code](error-syndrome.md)
- [The syndrome map is a homomorphism with kernel the normalizer](syndrome-map-is-a-homomorphism-with-kernel-the-normalizer.md)
- [Every syndrome is the syndrome of a Pauli operator](every-syndrome-is-the-syndrome-of-a-pauli-operator.md)
- [Logical Pauli operators of a stabilizer code](logical-pauli-operators-of-a-stabilizer-code.md)
- [Standard form of a stabilizer code](standard-form-of-a-stabilizer-code.md)
- [Encoding circuit for a stabilizer code](encoding-circuit-for-a-stabilizer-code.md)
- [Stabilizer codes from additive codes over GF(4)](stabilizer-codes-from-additive-codes-over-gf4.md)
- [The number of stabilizer states](number-of-stabilizer-states.md)
- [Pauli operators are orthogonal for the trace inner product](pauli-operators-form-an-orthogonal-basis.md)
- [Symplectic Gram–Schmidt over $\mathbb{F}_2$](symplectic-gram-schmidt-over-f2.md)
- [Graph state](graph-state.md)
- [Every stabilizer state is local-Clifford equivalent to a graph state](every-stabilizer-state-is-local-clifford-equivalent-to-a-graph-state.md)
- [Qudit Pauli operators over a finite field](qudit-pauli-operators-over-a-finite-field.md)
- [Qudit shift matrix](qudit-shift-matrix.md)
- [Qudit clock matrix](qudit-clock-matrix.md)
- [Unphased tensor-product Pauli matrix](qudit-tensor-pauli-matrix.md)
- [Qudit stabilizer codes correspond to symplectic self-orthogonal additive codes](qudit-stabilizer-codes-from-symplectic-self-orthogonal-codes.md)

## Related topics

- [Dimension of a stabilizer code](../stabilizer-codes/finrank-stabilizer-code.md): the dimension $2^{n-r}$ of a stabilizer code with $r$ independent generators.
- [Stabilizer codes: correctability criterion and distance](../stabilizer-codes-correctability-criterion-and-distance.md): correctability and distance in terms of the normalizer.
- [The Clifford group on $n$ qubits](../../../TheoryOfComputation/randomized-and-quantum-complexity/quantum-complexity-classes-and-hamiltonians/bounded-error-quantum-polynomial-time-bqp/clifford-group-on-n-qubits.md): the Clifford group and the projective Clifford group

## Sources

- D. Gottesman, *An introduction to quantum error correction and fault-tolerant quantum computation*, Proceedings of Symposia in Applied Mathematics 68 (2010), arXiv:0904.2557, Sections 2.3, 3.1 and 3.4.
- D. Gottesman, *Stabilizer codes and quantum error correction*, PhD thesis, California Institute of Technology (1997), arXiv:quant-ph/9705052, Chapters 3–4.
- J. Preskill, *Lecture Notes for Physics 229: Quantum Information and Computation*, Chapter 7 "Quantum Error Correction" (Caltech, 1998; https://www.preskill.caltech.edu/ph229/notes/chap7.pdf), Section 7.9.

- [Order of the Pauli group](card-eq-four-pow.md)

- [Commuting elements](commute-iff.md)

- [Adjoint](conj-transpose-to-matrix.md)

- [Inv mul cancel](inv-mul-cancel.md)

- [The form is alternating](is-alt-symplectic-form.md)

- [Hermitian elements](is-hermitian-to-matrix-iff.md)

- [Mul assoc](mul-assoc.md)

- [The form is nondegenerate](nondegenerate-symplectic-form.md)

- [One mul](one-mul.md)

- [Value of the symplectic form](symplectic-form-apply.md)

- [Matrix of an element](to-matrix.md)

- [The representation is faithful](to-matrix-injective.md)

- [Unitarity](to-matrix-mem-unitary-group.md)

- [`toMatrix` is multiplicative](to-matrix-mul.md)

- [Squares](to-matrix-mul-self.md)

- [To Matrix one](to-matrix-one.md)

- [Binary vector](vec.md)

- [Products become sums](vec-mul.md)

- [Stabilizer tableau](stabilizer-tableau.md)

- [A stabilizer tableau determines one state](finrank-state-space.md)

- [Joint `+1` eigenspace](mem-state-space-iff.md)

- [Tableau of a computational basis state](of-bit-string.md)

- [The tableau of `|0…0⟩` is `Z_0, …, Z_{n-1}`](of-bit-string-zero-row.md)

- [Semantics of a tableau](state-space.md)

- [The state of `ofBitString x`](state-space-of-bit-string.md)

- [The number of `n`-qubit stabilizer states up to global phase](stabilizer-state-count.md)
- [Product of controlled-`Z` gates over the edges](graph-cz.md)

- [Correlation operator `K_a` of a graph state](graph-corr.md)



- [Stabilizer tableau of a graph state](graph-tableau.md)

- [A `Z`-flip of the graph state](graph-zflip-vec.md)

- [Graph states are stabilizer states](graph-state-stabilizer.md)

- [Qubit Pauli operators as qudit Pauli operators](pauli-group-to-matrix-eq-qudit-pauli.md)

- [Commutation in the qudit error group](qudit-pauli-commute-iff.md)

- [Qudit Pauli operators form a nice error basis](qudit-pauli-nice-error-basis.md)
