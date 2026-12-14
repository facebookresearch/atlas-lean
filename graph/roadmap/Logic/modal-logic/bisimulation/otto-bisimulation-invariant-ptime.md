# Otto's capture of bisimulation-invariant PTIME

A class of finite rooted transition systems is closed under bisimulation and decidable in polynomial time exactly when it is definable in the higher-dimensional modal mu-calculus, a capturing result for bisimulation-invariant polynomial time.

**Theorem (Otto, 1999).** Consider finite rooted Kripke structures $(\mathcal K, s)$ over a fixed finite set of action labels and atomic propositions. A class $\mathcal Q$ of such structures is bisimulation-invariant PTIME if it is closed under bisimilarity of rooted structures and membership $(\mathcal K, s) \in \mathcal Q$ is decidable in time polynomial in $|\mathcal K|$. Then $\mathcal Q$ is bisimulation-invariant PTIME if and only if $\mathcal Q$ is definable by a formula of the higher-dimensional modal $\mu$-calculus $L_\mu^\omega$, whose formulas of dimension $k$ are evaluated on $k$-tuples of states and combine modalities, coordinate substitutions and least fixed points.

## Expansion

Evaluation of $L_\mu^\omega$ is in polynomial time by fixed-point iteration over the polynomially many $k$-tuples. For the converse, one defines the bisimulation quotient of the rooted structure together with a linear order on it. Bisimilarity of two states is a greatest fixed point definable on pairs of states, in dimension $2$; the linear order of the bisimulation classes is computed by a fixed-point refinement in the higher-dimensional calculus. On this ordered quotient, encoded with its labels and its root, polynomial-time queries are fixed-point definable by the Immerman–Vardi theorem, and the definition is pulled back to the original structure.

Key unstated prerequisites needed before this node is ready for formalization:

- Bisimulation quotients of finite Kripke structures and their canonical ordering by partition refinement
- Capture of PTIME by least fixed-point logic on ordered structures

## Depends on

None.

## Proof depends on

- [Immerman-Vardi: FO + least fixed point is P on ordered structures](../../../TheoryOfComputation/computational-complexity/descriptive-complexity/immerman-vardi-theorem/immerman-vardi.md)

## Sources

- M. Otto, "Bisimulation-invariant PTIME and higher-dimensional μ-calculus", Theoretical Computer Science 224(1–2) (1999), 237–265, [doi:10.1016/S0304-3975(98)00314-4](https://doi.org/10.1016/S0304-3975%2898%2900314-4) (main theorem).
