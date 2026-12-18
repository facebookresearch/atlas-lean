# Monadic Gödel logic is undecidable whenever infinitely many truth values lie below a value strictly less than 1

Let $V \subseteq [0, 1]$ contain $0$ and $1$ and be closed under infima and suprema in $[0, 1]$ (equivalently, a topologically closed subalgebra of the standard [Gödel chain](goedel-chains.md) $[0, 1]_{\mathrm{G}}$, hence a [complete lattice](../../../Order/lattices-boolean-algebras/complete-lattice.md) under the usual order on $[0, 1]$), and suppose there exists $p \in V$ with $p < 1$ such that the set $V_p = \{y \in V : y \leq p\}$ is infinite. Let $\mathcal{L}$ be a countable monadic first-order language (unary predicate symbols only, no constant or function symbols) containing at least two distinct unary predicate symbols. Fix a coding of the formulas of $\mathcal{L}$ by natural numbers that is computable in both directions (encoding a formula is computable, and from a natural number one can decide whether it codes an $\mathcal{L}$-formula and decode it). Then the set of codes of formulas in $\mathrm{monTAUT}_{V}\forall$ (the $\mathcal{L}$-formulas taking value $1$ in every $V$-model under every variable evaluation) is not [decidable by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

The page assumes that $\mathcal{L}$ has at least two distinct unary predicate symbols and fixes a coding computable in both directions.

## Remarks

The source's claims beyond the statement above. Baaz, Ciabattoni and Fermüller state Theorem 2 (Section 4, p. 7) for validity of monadic formulas in $\mathbf{G}_V$ without fixing a minimum number of unary predicate symbols or a coding of formulas; the proof reduces the classical theory $\mathbf{CE}$ using two distinct unary predicate symbols $P_1$ and $P_2$ (pp. 7–9). The page adds the assumption of at least two unary predicate symbols and the coding.

## Depends on

- [Gödel chains](goedel-chains.md)
- [Complete lattice](../../../Order/lattices-boolean-algebras/complete-lattice.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Monadic Gödel validity reduces validity in the theory of two equivalence relations](monadic-goedel-reduction-from-two-equivalence-relations.md)
- Undecidability of validity in the classical theory of two equivalence relations (A. Janiczak, Fundamenta Mathematicae 40, 1953, Theorem 2 (not read; unverified); cited by Baaz, Ciabattoni and Fermüller, Section 4, p. 7)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- M. Baaz, A. Ciabattoni and C. G. Fermüller, "Monadic Fragments of Gödel Logics: Decidability and Undecidability Results", in *Logic for Programming, Artificial Intelligence, and Reasoning (LPAR 2007)*, Lecture Notes in Computer Science 4790, Springer, 2007, pp. 77–91, doi:10.1007/978-3-540-75560-9_8 (not read; unverified); read in the authors' 15-page copy at <https://www.logic.at/staff/agata/lpar07.pdf>, whose page numbers are cited: Section 2, pp. 2–4, and Section 4, Theorem 2 with proof, pp. 7–9.
