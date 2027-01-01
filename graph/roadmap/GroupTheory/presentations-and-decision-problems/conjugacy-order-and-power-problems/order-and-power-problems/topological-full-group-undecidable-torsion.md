# Topological full groups of higher-dimensional full shifts have finitely generated subgroups with undecidable torsion problem

For $d \ge 2$, the topological full group of the full $\mathbb{Z}^d$-shift on at least two symbols contains a finitely generated subgroup with undecidable torsion problem; for $d = 1$ the corresponding finite-state machine groups have decidable torsion problem.

Let $A$ be a finite alphabet with $|A| \ge 2$, $d \ge 1$, and $\sigma$ the shift action of $\mathbb{Z}^d$ on $A^{\mathbb{Z}^d}$. The topological full group of the full $\mathbb{Z}^d$-shift is the group of homeomorphisms $f$ of $A^{\mathbb{Z}^d}$ for which there is a continuous map $c\colon A^{\mathbb{Z}^d} \to \mathbb{Z}^d$ with $f(x) = \sigma^{c(x)}(x)$ for all $x$. If $d \ge 2$, this group contains a finitely generated subgroup with undecidable torsion problem (Corollary 1.5 of the source).

More generally (Theorem 1.4), the group of reversible finite-state machines on $n \ge 2$ symbols, $k \ge 1$ states and dimension $d$ has decidable torsion problem if $d = 1$, and contains a finitely generated subgroup with undecidable torsion problem if $d \ge 2$; finite-state machines with a single state are exactly the elements of the topological full group.

## Depends on

- [Solvable torsion problem](solvable-torsion-problem.md)
- [Group](../../../group-basics/group.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Homeomorphism](../../../../Topology/topological-spaces/homeomorphism.md)
- [Finite State Machines](../groups-of-reversible-turing-machines/reversible-finite-state-automata.md): with sites $\mathbb Z^d$, the reversible finite-state automata defined there are the reversible read-only machines used here.

## Proof depends on


- [An idempotent crossing relation witnesses an infinite machine subgroup](one-dimensional-crossing-criterion.md)
- [Two-arrow snake tiling](two-arrow-snake-tiling.md)
- [The snake-following machine has finite order exactly when no snake exists](snake-following-machine-order.md)

## Expansion

A reversible read-only machine leaves the tape fixed, so the proof tracks the head and its state. In one dimension the crossing criterion records the witness obtained by finite Ramsey's theorem for rules that read one symbol and move at most one cell. The general finiteness decision still requires the effective higher-block recoding to these rules and the two searches: stabilization of the enumeration of distinct products for finiteness, and a traversable word with an idempotent crossing relation for infinitude. The torsion decision is the singleton case.

In dimension two the variable-alphabet snake-following rule establishes the equivalence between finite order and absence of a snake. The undecidability argument still requires Kari's undecidability result in the two-arrow formulation, the coding on a fixed alphabet with a fixed number of states (including one state), and the finite family of machines that simulates the rule on valid encodings while ensuring bounded periods on malformed configurations in the no-snake case. The higher-dimensional conclusion uses the embedding obtained by confining head motion to two coordinate directions, and the full-group conclusion uses the identification of one-state machines with the topological full group.

## Sources

- S. Barbieri, J. Kari and V. Salo, "The group of reversible Turing machines: subgroups, generators, and computability", Forum of Mathematics, Sigma 13 (2025), article e176, https://doi.org/10.1017/fms.2025.10118 (corrigendum: article e186, https://doi.org/10.1017/fms.2025.10142); read in arXiv:2303.17270v1 (Theorem 1.4 and Corollary 1.5 of arXiv:2303.17270v1).
