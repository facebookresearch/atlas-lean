# Atomic query answering in future TEL◯ with rigid concept names is undecidable

There is no algorithm that decides, given a TBox $\mathcal T$ of the [future fragment](future-fragment.md) of TEL◯ extended with [rigid concept names](rigid-concept-names.md), a [temporal ABox](temporal-abox.md) $\mathcal A$ and a fact $A(a, n)$, whether every [model](tel-next-entailment.md) of $(\mathcal T, \mathcal A)$ that respects the rigid concept names is a model of $A(a, n)$: [temporal atomic query answering](temporal-atomic-query-answering.md) with these TBoxes is undecidable in combined complexity. With inputs coded as on that page, the set of codes of the inputs for which the entailment holds is not [decidable by a multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source's claims beyond the statement above. "Theorem 26. TAQA is undecidable, for combined complexity, with $\mathcal{TEL}^{\bigcirc}$-TBoxes and with $\mathcal{TEL}^{\bigcirc}_{\mathit{future}}$-TBoxes extended with rigid concept names." (Section 5.1, p. 6); [Atomic query answering in TEL◯ is undecidable](atomic-query-answering-is-undecidable.md) states its first part. "It is known that rigid concept names can be simulated with rigid role names if the language allows for the concept $\top$ (which is such that $\top^{\mathcal I_i} = \Delta^{\mathfrak J}$ for every $\mathfrak J=(\Delta^{\mathfrak J}, (\mathcal I_i)_{i\in\mathbb Z})$ and $i\in\mathbb Z$, and is not allowed in the original definition of $\mathcal{TEL}^{\bigcirc}$ by Gutiérrez-Basulto et al. [27]): adding $C\equiv \exists r . \top$ for a fresh $r \in \mathsf{N_R^{rig}}$ to the TBox makes $C$ rigid. It thus follows from Theorem 26 that TAQA is undecidable also if one extends $\mathcal{TEL}^{\bigcirc}_{\mathit{future}}$ with $\top$." (Section 5.1, p. 6).

## Depends on

- [The future fragment of TEL◯](future-fragment.md)
- [TEL◯ with rigid concept names](rigid-concept-names.md)
- [Temporal ABoxes](temporal-abox.md)
- [Models and entailment in TEL◯](tel-next-entailment.md)
- [Temporal atomic query answering](temporal-atomic-query-answering.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [From unary conjunctive grammars to future TEL◯-TBoxes](unary-conjunctive-grammar-to-future-tbox.md)
- [Entailment in TEL◯ coincides with derivability](entailment-iff-derivable.md)
- [Equivalence to a fixed language, finiteness and regularity of unary conjunctive grammars are undecidable](../../../../../TheoryOfComputation/automata-and-formal-languages/context-free-closure-pumping-and-extensions/conjunctive-grammars-over-a-unary-alphabet/decision-problems-for-unary-conjunctive-grammars.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- C. Bourgaux, A. Gnatenko and M. Thomazo, "Analysing temporal reasoning in description logics using formal grammars", in *ECAI 2025*, Frontiers in Artificial Intelligence and Applications, IOS Press, 2025, doi:[10.3233/FAIA251004](https://doi.org/10.3233/FAIA251004); read in its extended version [arXiv:2508.00575v1](https://arxiv.org/abs/2508.00575v1), whose numbering and page numbers are used: Theorem 26, its proof and the paragraph after it, Section 5.1, p. 6, which reduces the emptiness problem of Theorem 9 (i), p. 3. The authors' extended abstract in *Proceedings of IJCAI 2026*, pp. 8232–8236, doi:[10.24963/ijcai.2026/918](https://doi.org/10.24963/ijcai.2026/918), which assumes throughout that all role names in TBoxes are rigid (Section 3, p. 8234), states it for TBoxes without local role names as Theorem 8, p. 8235.
