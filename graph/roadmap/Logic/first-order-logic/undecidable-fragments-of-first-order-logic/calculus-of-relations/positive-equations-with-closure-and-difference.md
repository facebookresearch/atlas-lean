# Positive relation equations with closure and difference are Π⁰₁-complete

**Theorem (Nakamura).** The equational theory of $\mathrm{PCoR}_{\{*,\bar I\}}$ is undecidable and $\Pi^0_1$-complete under computable many-one reductions.

The input consists of two [positive relation terms with reflexive transitive closure and the difference constant](positive-and-existential-relation-terms.md). The question is whether they agree for every assignment of binary relations to their letters on every nonempty set, finite or infinite. The number of distinct letters is not fixed in advance.

## Depends on

- [Positive and existential relation terms with closure](positive-and-existential-relation-terms.md)
- [The arithmetical class $\Pi_n$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The equational theory of the existential calculus with closure is in Π⁰₁](existential-equations-upper-bound.md)
- [The hierarchy is closed under computable precomposition](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/comp-closure.md)
- [Graph loops and the lower bound for positive equations with difference](graph-loops-and-equational-hardness.md)
- [The halting problem is undecidable by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)
- [The halting problem is recognizable by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-recognizable-halting.md)
- [Multi-stack recognizable predicates are exactly the r.e. predicates](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable-iff-re-pred.md)
- [Σ₁ is the class of recursively enumerable predicates](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Y. Nakamura, *Undecidability of the Positive Calculus of Relations with Transitive Closure and Difference: Hypothesis Elimination Using Graph Loops*, RAMiCS 2024, [accepted paper](https://ramics-conf.github.io/2024/#accepted), [conference abstract](https://easychair.org/smart-program/AiML2024/2024-08-21.html#talk:267172) (undecidability and completeness).
- Y. Nakamura, *Undecidability of the Emptiness Problem of Deterministic Propositional While Programs with Graph Loop: Hypothesis Elimination Using Loops*, [arXiv:2504.20415v2](https://arxiv.org/abs/2504.20415v2), 2026 revision, Section 1 (pp. 2–3, including the comparison with the conference proof), Corollary 8.2 (pp. 36–37) and Table 2(a) (p. 45).
