# The Σ₄ theory of Young's lattice with a constant is undecidable

Let $\mathcal P$ be the set of all integer partitions, including the empty partition, ordered by containment of their Young diagrams as in [Young's lattice](young-s-lattice.md), and $\mathbf Y^\ast = \langle \mathcal P, \le, [1] + [1] \rangle$ Young's lattice with a constant for the partition $(1, 1)$. A partition $[n]$ with a single part is *total*, a partition $m[1]$ all of whose parts are $1$ is *trivial*, and the empty partition is both. A formula is $\Pi_n$ ($\Sigma_n$) if it is equivalent to a prenex formula with $n$ alternating blocks of quantifiers beginning with a universal (existential) block, and $\Delta_0$ if it has no quantifiers.

Wires’s Theorem 3.15 states that the set of $\Sigma_4$ sentences true in $\mathbf Y^\ast$ is undecidable.

The proposed proof interprets arithmetic on the total partitions. Given the advertised $\Pi_3$ definitions of its operations, one would introduce existential variables for intermediate term values and conjoin the positive operation-graph assertions. An existential block followed by a $\Pi_3$ matrix is $\Sigma_4$. The needed definability bounds remain to be verified, as recorded below.

## Depends on

- [Young's lattice](young-s-lattice.md)
- [Complete theory of a first-order structure](../../../Logic/first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

- [Total and trivial partitions are definable in Young's lattice with a constant](total-and-trivial-partitions-are-definable-in-young-s-lattice.md)
- [Addition of total partitions is Π₃-definable in Young's lattice with a constant](addition-of-total-partitions-is-pi3-definable-in-young-s-lattice.md)
- [Multiplication of total partitions is Π₃-definable in Young's lattice with a constant](multiplication-of-total-partitions-is-pi3-definable-in-young-s-lattice.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Halting is undecidable](../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Expansion

The step from Matiyasevich's theorem is direct once addition and multiplication of total partitions are $\Pi_3$-definable, but the source's proofs of those two definitions have gaps, described on their pages; this page stays a planned node until they are repaired.

## Sources

- Alexander Wires, "Complexity in Young's lattice", *Annals of Pure and Applied Logic* 173(4), 2022, article 103075, doi:[10.1016/j.apal.2021.103075](https://doi.org/10.1016/j.apal.2021.103075); read as arXiv:1907.13360v1, <https://arxiv.org/abs/1907.13360v1>, whose numbering is used: Section 2 (prenex classes) and Section 3, the paragraph before Theorem 3.15 and Theorem 3.15.
