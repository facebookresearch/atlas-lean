# Atomic query answering with TEL◯-TBoxes is undecidable

There is no algorithm that decides, given a [TEL◯-TBox](tel-next-tbox.md) $\mathcal T$, a [temporal ABox](temporal-abox.md) $\mathcal A$ and a fact $A(a, n)$, whether $(\mathcal T, \mathcal A) \models A(a, n)$ in the sense of [entailment in TEL◯](tel-next-entailment.md): [temporal atomic query answering](temporal-atomic-query-answering.md) with TEL◯-TBoxes is undecidable in combined complexity. With inputs coded as on that page, the set of codes of the inputs with $(\mathcal T, \mathcal A) \models A(a, n)$ is not [decidable by a multi-stack machine](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source's claims beyond the statement above. Theorem 26 of the source (Section 5.1, p. 6) also gives undecidability in combined complexity for TBoxes of the future fragment extended with rigid concept names; [Atomic query answering in future TEL◯ with rigid concept names is undecidable](future-rigid-atomic-query-answering-is-undecidable.md) states that part. The abstract (p. 1) derives the result from the correspondence between fragments of TEL◯ and conjunctive grammars, which also shows that ultimate periodicity fails for TEL◯, and says that it settles a question open since TEL◯ was introduced. Section 5.1 (p. 6) adds that Theorem 26 gives no undecidability in data complexity, but that it rules out any computable way of producing, from a TBox $\mathcal T$, an algorithm for TAQA with $\mathcal T$ fixed.

## Depends on

- [TBoxes of the temporal description logic TEL◯](tel-next-tbox.md)
- [Temporal ABoxes](temporal-abox.md)
- [Models and entailment in TEL◯](tel-next-entailment.md)
- [Temporal atomic query answering](temporal-atomic-query-answering.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [From unary conjunctive grammars to future TEL◯-TBoxes](unary-conjunctive-grammar-to-future-tbox.md)
- [Entailment in TEL◯ coincides with derivability](entailment-iff-derivable.md)
- [Equivalence to a fixed language, finiteness and regularity of unary conjunctive grammars are undecidable](../../../../../TheoryOfComputation/automata-and-formal-languages/context-free-closure-pumping-and-extensions/conjunctive-grammars-over-a-unary-alphabet/decision-problems-for-unary-conjunctive-grammars.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- C. Bourgaux, A. Gnatenko and M. Thomazo, "Analysing temporal reasoning in description logics using formal grammars", in *ECAI 2025*, Frontiers in Artificial Intelligence and Applications, IOS Press, 2025, doi:[10.3233/FAIA251004](https://doi.org/10.3233/FAIA251004); read in its extended version [arXiv:2508.00575v1](https://arxiv.org/abs/2508.00575v1), whose numbering and page numbers are used: the abstract, p. 1, and Theorem 26 and its proof, Section 5.1, p. 6, which reduces the emptiness problem of Theorem 9 (i), p. 3. The authors' extended abstract in *Proceedings of IJCAI 2026*, pp. 8232–8236, doi:[10.24963/ijcai.2026/918](https://doi.org/10.24963/ijcai.2026/918), which assumes throughout that every role name of a TBox is rigid (Section 3, p. 8234), states it for TBoxes without local role names as Theorem 8, p. 8235.
