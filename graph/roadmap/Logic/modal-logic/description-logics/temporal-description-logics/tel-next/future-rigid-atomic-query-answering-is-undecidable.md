# Atomic query answering in future TEL◯ with rigid concept names is undecidable

There is no algorithm that decides, given a TBox $\mathcal T$ of the [future fragment](future-fragment.md) of TEL◯ extended with [rigid concept names](rigid-concept-names.md), a [temporal ABox](temporal-abox.md) $\mathcal A$ and a fact $A(a, n)$, whether every [model](tel-next-entailment.md) of $(\mathcal T, \mathcal A)$ that respects the rigid concept names is a model of $A(a, n)$: [temporal atomic query answering](temporal-atomic-query-answering.md) with these TBoxes is undecidable in combined complexity. With inputs coded as on that page, the set of codes of the inputs for which the entailment holds is not [decidable by a multi-stack machine](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source's claims beyond the statement above. Theorem 26 of the source (Section 5.1, p. 6) also gives undecidability in combined complexity for $\mathcal{TEL}^{\bigcirc}$-TBoxes; [Atomic query answering with TEL◯-TBoxes is undecidable](atomic-query-answering-is-undecidable.md) states that part. The paragraph after its proof (Section 5.1, p. 6) recalls that rigid role names can simulate rigid concept names once the concept $\top$ is available, where $\top$ denotes the whole domain $\Delta^{\mathfrak J}$ at every time point and is not part of the original definition of TEL◯ by Gutiérrez-Basulto et al. (its reference [27]): for a fresh $r \in \mathsf{N_R^{rig}}$, adding $C \equiv \exists r.\top$ to the TBox makes $C$ rigid. From this and Theorem 26 the source concludes that TAQA stays undecidable for the future fragment extended with $\top$.

## Depends on

- [The future fragment of TEL◯](future-fragment.md)
- [TEL◯ with rigid concept names](rigid-concept-names.md)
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

- C. Bourgaux, A. Gnatenko and M. Thomazo, "Analysing temporal reasoning in description logics using formal grammars", in *ECAI 2025*, Frontiers in Artificial Intelligence and Applications, IOS Press, 2025, doi:[10.3233/FAIA251004](https://doi.org/10.3233/FAIA251004); read in its extended version [arXiv:2508.00575v1](https://arxiv.org/abs/2508.00575v1), whose numbering and page numbers are used: Theorem 26, its proof and the paragraph after it, Section 5.1, p. 6, which reduces the emptiness problem of Theorem 9 (i), p. 3. The authors' extended abstract in *Proceedings of IJCAI 2026*, pp. 8232–8236, doi:[10.24963/ijcai.2026/918](https://doi.org/10.24963/ijcai.2026/918), which assumes throughout that every role name of a TBox is rigid (Section 3, p. 8234), states it for TBoxes without local role names as Theorem 8, p. 8235.
