# Encoded circuit laws

For a well-formed gate on positions $i<j<N$, put the selected bits first, in the order $(s_i,s_j)$, and keep the remaining bits in their original relative order. If $P$ is this change from register coordinates to [local and spectator coordinates](../../../../QuantumInformation/quantum-operations/finite-unitary-quantum-circuits/split-wires.md), the gate matrix in the original coordinates is $P^*(U\otimes I_{2^{N-2}})P$: the [local gate acts as the identity on the spectator wires](../../../../QuantumInformation/quantum-operations/finite-unitary-quantum-circuits/place.md). Here $U$ uses pair index $2s_i+s_j$; the lower-numbered wire is the first member of the pair.

- [Applying a 2-local gate to a state](apply-gate.md)
- [Matrix of an encoded two-qubit gate](gate-matrix.md)
- [A well-formed gate acts by its register matrix](apply-gate-as-matrix.md)
- [Unitarity of a well-formed encoded gate](gate-matrix-unitary.md)
- [A well-formed circuit preserves the squared norm](circuit-preserves-squared-norm.md)
- [The BQP initial state has unit norm](initial-state-unit-norm.md)
- [Applying concatenated gate lists](applying-concatenated-circuits.md)

For a unit vector, the acceptance and rejection weights $A$ and $R$ both lie in $[0,1]$ and satisfy $A+R=1$. For $N\geq 1$ they are the [Born probabilities](../../../../QuantumInformation/quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md) for outcomes $1$ and $0$ on the least significant qubit. For $N=0$ the encoded sums give $A=0$ and $R=1$; there is no qubit to measure.

- [Acceptance weight is nonnegative](acceptance-nonnegative.md)
- [Acceptance probability of a unit vector is at most one](acceptance-at-most-one.md)
- [Acceptance and rejection weights sum to the squared norm](acceptance-plus-rejection.md)
