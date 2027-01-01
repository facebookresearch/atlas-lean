# Encoded quantum circuit semantics

[Gate application](../time-and-space-complexity-classes/apply-gate.md) is defined for arbitrary
encoded entries. A [well-formed gate](../time-and-space-complexity-classes/qgate-well-formed.md)
acts on two distinct qubits in the register and has a unitary entry matrix.

## Unitarity

- [Matrix action of a well-formed gate](gate-action.md)
- [Unitarity on the full register](gate-unitarity.md)

## Norm preservation

- [Norm preservation by a quantum circuit](circuit-norm.md)
- [Unit norm of the BQP initial state](initial-state-norm.md)

## Probabilities

For a unit vector, the acceptance probability lies in $[0,1]$ and the acceptance
and rejection probabilities sum to $1$.

- [Nonnegativity of the acceptance weight](acceptance-nonnegative.md)
- [Total weight of acceptance and rejection](acceptance-and-rejection.md)
- [Upper bound on the acceptance probability](acceptance-upper-bound.md)

## Composition

- [Composition of encoded circuits](circuit-composition.md)

## Sources

- R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6, §2.1.2 (quantum circuits as products of unitary gates; background).
