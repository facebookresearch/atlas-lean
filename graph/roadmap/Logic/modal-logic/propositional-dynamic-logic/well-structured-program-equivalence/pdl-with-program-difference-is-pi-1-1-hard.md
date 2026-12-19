# Validity in PDL with program difference is Π¹₁-hard

PDL with program difference adds to the [PDL programs](../propositional-dynamic-logic-pdl/program.md) the programs $p - q$, for programs $p$ and $q$. In a [PDL model](../propositional-dynamic-logic-pdl/model.md), $p - q$ denotes $\{(a, b) \mid (a, b) \in R_p \text{ and } (a, b) \notin R_q\}$, and the other programs and the [formulas](../propositional-dynamic-logic-pdl/formula.md) are interpreted as in [PDL](../propositional-dynamic-logic-pdl/sat.md), with the [relations of PDL programs](../propositional-dynamic-logic-pdl/prog-rel.md). The page takes the atomic programs to be $a_0, a_1, a_2, \dots$ and the atomic propositions to be $q_0, q_1, q_2, \dots$, indexed by the natural numbers. Each formula has a natural-number code, given by a computable injective map whose set of codes is decidable and whose decoding is computable, and a set $X$ of formulas is *$\Pi^1_1$-hard* when every set $A \subseteq \mathbb{N}$ in the class $\Pi^1_1$ of the [analytical hierarchy](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md) many-one reduces to it: some computable function $f : \mathbb{N} \to \mathbb{N}$, which need not be injective, has $n \in A$ exactly when $f(n)$ is the code of a formula in $X$, as in [Σ¹₁-hardness under many-one reductions](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md). Then the set of formulas of PDL with program difference valid over all PDL models is $\Pi^1_1$-hard. The same holds for PDL with program complementation, whose programs $\overline{p}$ denote $(W \times W) \setminus R_p$ in a model with set of worlds $W$.

## Proof sketch

The source's proof (p. 6) expresses intersection by difference, as $p \cap q = p - (p - q)$, and then the fixed-point test, as $\mathrm{fix}(p) = (\langle p \rangle \mathsf{T}) \land ([p - (p \cap \mathsf{skip})]\mathsf{F})$, so that Theorem 4.1 applies. For complementation the source observes that difference can be written with complementation (p. 6).

## Depends on

- [PDL programs](../propositional-dynamic-logic-pdl/program.md)
- [PDL formulas](../propositional-dynamic-logic-pdl/formula.md)
- [PDL model](../propositional-dynamic-logic-pdl/model.md)
- [Relation denoted by a PDL program](../propositional-dynamic-logic-pdl/prog-rel.md)
- [Satisfaction of PDL formulas](../propositional-dynamic-logic-pdl/sat.md)
- [Analytical hierarchy](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md)

## Proof depends on

- [Validity in well-structured PDL with the fixed-point test is Π¹₁-hard](validity-with-fix-is-pi-1-1-hard.md)
- [The fixed-point test](fixed-point-test.md)
- [Guarded while loop in PDL](../partial-correctness-and-loop-invariants-for-pdl/while-do.md)

## Expansion

The source derives the corollary from Theorem 4.1 (p. 6). Besides the steps listed on the [page for Theorem 4.1](validity-with-fix-is-pi-1-1-hard.md), the derivation needs a page for each of these steps:

- a computable translation of the formulas of [well-structured PDL with the fixed-point test](well-structured-pdl-with-fix.md) into formulas of PDL with program difference that hold at the same states of every PDL model: while loops become guarded loops, the identity program becomes $\mathsf{T}?$ (p. 7), $p \cap q$ becomes $p - (p - q)$, and $\mathrm{fix}(p)$ becomes $(\langle p \rangle \mathsf{T}) \land ([p - (p \cap \mathsf{T}?)]\mathsf{F})$ (p. 6, with $\mathsf{skip}$ written as $\mathsf{T}?$), each identity holding in every model, so that validity of a formula and of its translation agree;
- for program complementation, a computable translation of program difference that preserves the relation of every program in every model, writing $p - q$ as $\overline{\overline{p} \cup q}$.

## Sources

- R. Goldblatt and M. Jackson, "Well-structured program equivalence is highly undecidable", *ACM Transactions on Computational Logic* 13(3), Article 26, 2012, doi:[10.1145/2287718.2287726](https://doi.org/10.1145/2287718.2287726); read as [arXiv:1103.1433v1](https://arxiv.org/abs/1103.1433v1), whose page numbers are used: Section 4, pp. 4 and 6 (the atomic propositions and programs of the encoding, program difference, Corollary 4.3 and its proof).
