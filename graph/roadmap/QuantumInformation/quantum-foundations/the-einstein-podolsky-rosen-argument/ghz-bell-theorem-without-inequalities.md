# Greenberger–Horne–Shimony–Zeilinger: Bell's theorem without inequalities

For the three-qubit GHZ state, the products of local Pauli outcomes in four measurement settings are fixed with certainty, and no single local deterministic preassignment of values reproduces all four perfect correlations, refuting local realism without a statistical inequality.

**Theorem (Greenberger–Horne–Shimony–Zeilinger, 1990).** Let $|\mathrm{GHZ}\rangle = (|000\rangle + |111\rangle)/\sqrt{2}$. Then $|\mathrm{GHZ}\rangle$ is a simultaneous eigenvector of the commuting operators

$$
X \otimes X \otimes X, \quad X \otimes Y \otimes Y, \quad Y \otimes X \otimes Y, \quad Y \otimes Y \otimes X
$$

with eigenvalues $+1, -1, -1, -1$ respectively. Consequently there is no single assignment of values $x_k, y_k \in \{\pm 1\}$ ($k = 1, 2, 3$) to the local observables $X$ and $Y$ of the three qubits, independent of which observables the other parties measure, that reproduces the perfectly correlated products in all four settings simultaneously: such an assignment would satisfy $x_1 x_2 x_3 = 1$ and $x_1 y_2 y_3 = y_1 x_2 y_3 = y_1 y_2 x_3 = -1$, whose product gives $x_1 x_2 x_3 = -1$, a contradiction. For any one of the four settings taken alone, an assignment matching its product exists; the contradiction concerns the four settings together, as tested across different runs.

## Expansion

The eigenvalue equations are direct computations using $X|0\rangle = |1\rangle$, $Y|0\rangle = i|1\rangle$, $Y|1\rangle = -i|0\rangle$. The contradiction follows by multiplying the last three constraints, in which each $y_k$ appears twice and squares to one, leaving $x_1 x_2 x_3 = -1$. EPR's criterion of reality, applied to the perfect correlations, would require such a local assignment.

Key unstated prerequisites needed before this node is ready for formalization:

- Pauli operators on qubits and their action on computational basis states.
- Joint eigenvectors of commuting tensor products of Pauli operators.
- The EPR criterion of reality and local deterministic hidden-variable assignments.

## Depends on

- [Incompleteness](incompleteness.md)
- [Bell basis and maximally entangled states](../bell-basis-and-maximally-entangled-states.md)

## Proof depends on

- [Incompleteness](incompleteness.md)
- [Bell basis and maximally entangled states](../bell-basis-and-maximally-entangled-states.md)

## Sources

- D. M. Greenberger, M. A. Horne, A. Shimony and A. Zeilinger, “Bell’s theorem without inequalities”, *American Journal of Physics* 58(12) (1990), 1131–1143, [doi:10.1119/1.16243](https://doi.org/10.1119/1.16243) (the three-particle argument for the four product observables of the GHZ state, with its derivation of the contradiction for local deterministic value assignments).
