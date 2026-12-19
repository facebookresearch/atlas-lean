# Monadic Gödel logic is undecidable whenever infinitely many truth values lie below a value strictly less than 1

Let $V \subseteq [0, 1]$ be an infinite closed Gödel set (containing $0$ and $1$ and closed under infima and suprema in $[0, 1]$, equivalently an infinite topologically closed subalgebra of the standard [Gödel chain](goedel-chains.md) $[0, 1]_{\mathrm{G}}$, hence a [complete lattice](../../../Order/lattices-boolean-algebras/complete-lattice.md) under the usual order on $[0, 1]$), and suppose there exists $p \in V$ with $p < 1$ such that the set $V_p = \{y \in V : y \leq p\}$ is infinite. Let $\mathcal{L}$ be a countable monadic first-order language (unary predicate symbols only, no constant or function symbols) containing at least two distinct unary predicate symbols. Fix a coding of the formulas of $\mathcal{L}$ by natural numbers that is computable in both directions (encoding a formula is computable, and from a natural number one can decide whether it codes an $\mathcal{L}$-formula and decode it). Then the set of codes of formulas in $\mathrm{monTAUT}_{V}\forall$ (the $\mathcal{L}$-formulas taking value $1$ in every $V$-model under every variable evaluation) is not [decidable by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

The page assumes that $\mathcal{L}$ has at least two distinct unary predicate symbols and fixes a coding computable in both directions.

## Remarks

The source's claims beyond the statement above. Baaz, Ciabattoni and Fermüller state Theorem 2 (Section 4, p. 7) for validity of monadic formulas in $\mathbf{G}_V$ without fixing a minimum number of unary predicate symbols or a coding of formulas; the proof reduces validity in the equality-free classical theory $\mathbf{CE}$ of two equivalence relations to monadic Gödel validity $\mathrm{monTAUT}_V\forall$ using two distinct unary predicate symbols $P_1$ and $P_2$, assuming without loss of generality that $\mathbf{CE}$-formulas are in prenex normal form (pp. 7-9). The page adds the assumption of at least two unary predicate symbols and the coding.

## Depends on

- [Gödel chains](goedel-chains.md)
- [Complete lattice](../../../Order/lattices-boolean-algebras/complete-lattice.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Validity in the classical equality-free theory of two equivalence relations is undecidable](validity-in-two-equivalence-relations-undecidable.md)
- [Prenex transformation preserves equivalence](../automated-deduction/prenex-transformation-preserves-equivalence.md), for transforming closed $\mathbf{CE}$-formulas into equivalent prenex form
- [Equivalent CNF](../../propositional-logic/normal-forms-and-cnf-transformations/conjunctive-normal-form/satisfies-to-cnf-iff.md), for converting the quantifier-free matrix into an equivalent conjunctive normal form
- [Translation of two equivalence relations into monadic Gödel logic](monadic-goedel-translation-of-two-equivalence-relations.md), mapping each prenex conjunctive normal form formula $S$ to $S^\sharp$
- [Validity in the theory of two equivalence relations reduces to monadic Gödel validity](monadic-goedel-reduction-from-two-equivalence-relations.md), giving $S$ valid in $\mathbf{CE}$ if and only if $S^\sharp \in \mathrm{monTAUT}_{V}\forall$
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- M. Baaz, A. Ciabattoni and C. G. Fermüller, "Monadic Fragments of Gödel Logics: Decidability and Undecidability Results", in *Logic for Programming, Artificial Intelligence, and Reasoning (LPAR 2007)*, Lecture Notes in Computer Science 4790, Springer, 2007, pp. 77–91, doi:10.1007/978-3-540-75560-9_8 (not read; unverified); read in the authors' 15-page copy at <https://www.logic.at/staff/agata/lpar07.pdf>, whose page numbers are cited: Section 2, pp. 2–4, and Section 4, Theorem 2 with proof, pp. 7–9.
