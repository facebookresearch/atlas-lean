# Fault-tolerant gates

Gates on encoded data must not spread one fault into several errors in a block. Transversal gates, which act qubit by
qubit across blocks, have this property: among stabilizer codes, bitwise CNOT preserves two identical blocks exactly for
CSS codes, and Steane's code has all Clifford gates transversal. The Eastin–Knill theorem shows that no code that detects single-qubit errors has a universal
transversal gate set, so a non-Clifford gate is added through magic states: one copy of the magic state $|A\rangle$, Clifford
gates and a measurement implement $T$ exactly up to a global phase, and noisy magic states whose fidelity exceeds the distillation thresholds can
be distilled, while mixtures of stabilizer states give no advantage.

- [Transversal gate](transversal-gate.md)
- [Transversal CNOT and CSS codes](transversal-cnot-and-css-codes.md)
- [Steane's code has transversal Clifford gates](steane-code-has-transversal-clifford-gates.md)
- [The Eastin–Knill theorem](eastin-knill-theorem.md)
- [Magic states](magic-state.md)
- [Magic-state injection](magic-state-injection.md)
- [Clifford operations with magic states are universal](clifford-operations-with-magic-states-are-universal.md)
- [Clifford computations with mixtures of stabilizer states are classically simulable](mixtures-of-stabilizer-states-give-no-quantum-advantage.md)
- [Magic-state distillation](magic-state-distillation.md)
- [The logical unitaries of a code form a group](logical-unitaries-of-a-code-form-a-group.md)
- [The logical unitaries in a compact Lie group form a Lie subgroup](logical-unitaries-in-a-lie-group-form-a-lie-subgroup.md)
- [The identity component of the logical product unitaries acts on the code as a phase](identity-component-of-logical-product-unitaries-acts-as-a-phase.md)
- [Transversal gates are fault tolerant](transversal-gates-are-fault-tolerant.md)
- [Fault-tolerant preparation of encoded ancilla states for the seven-qubit code](fault-tolerant-preparation-of-encoded-ancilla-states.md)
- [Fifteen-to-one distillation of $H$-type magic states](fifteen-to-one-distillation-of-h-type-magic-states.md)
- [Five-to-one distillation of $T$-type magic states](five-to-one-distillation-of-t-type-magic-states.md)
- [Gate teleportation](gate-teleportation.md)
- [Universality from transversal gates and gauge fixing](universality-from-transversal-gates-and-gauge-fixing.md)
- [Robustness of magic](robustness-of-magic.md)
- [Strict two-block verification of Steane stabilizer ancillas](steane-two-block-ancilla-screen.md)
- [Ideal cat-state readout of the Steane magic-state observable](steane-cat-clifford-readout.md)
- [Fault-free two-round Steane magic-state preparation](ideal-steane-magic-state-preparation.md)
- [Two T-type magic states yield a phase ancilla](t-type-parity-phase-ancilla.md)
- [Heralded implementation of the minus-pi-over-six phase gate](t-type-phase-gate-implementation.md)
- [Abort and error bounds for budgeted magic-state simulation](magic-state-simulation-error-budget.md)

## Related topics

- [Clifford group](../clifford-group/README.md): the gates that stabilizer codes implement most easily.
- [Universal gate sets](../universal-gate-sets/README.md): Clifford plus $T$.

## Sources

- D. Gottesman, *Stabilizer codes and quantum error correction*, PhD thesis, California Institute of Technology (1997), arXiv:quant-ph/9705052, Chapter 5.
- D. Gottesman, *An introduction to quantum error correction and fault-tolerant quantum computation*, Proceedings of Symposia in Applied Mathematics 68 (2010), arXiv:0904.2557, Section 4.
- B. Eastin and E. Knill, *Restrictions on transversal encoded quantum gate sets*, Phys. Rev. Lett. 102 (2009), 110502, arXiv:0811.4262.
- S. Bravyi and A. Kitaev, *Universal quantum computation with ideal Clifford gates and noisy ancillas*, Phys. Rev. A 71 (2005), 022316, arXiv:quant-ph/0403025.


- [A transversal gate keeps a local error in its group](conj-transpose-preserves-group.md)

- [Entrywise test for transversality](is-transversal-gate-iff-entries.md)
