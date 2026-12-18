# Semilinearity of the entailed time shifts of future TEL◯-TBoxes is undecidable

There is no algorithm that decides, given a TBox $\mathcal T$ of the [future fragment](future-fragment.md) of TEL◯ and concept names $A, B \in \mathsf{N_C}(\mathcal T)$, whether the set

$$
\{ n \in \mathbb N \mid \mathcal T \models A \sqsubseteq \bigcirc^n B \}
$$

is a [semilinear](semilinear-sets-of-integer-vectors.md) subset of $\mathbb Z$.

The page assumes that the triples $(\mathcal T, A, B)$ are written as bitstrings and coded by natural numbers as the inputs of [temporal atomic query answering](temporal-atomic-query-answering.md) are; the set of codes of the triples for which this set is semilinear is then not [decidable by a multi-stack machine](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source's claims beyond the statement above. The source does not say how the triples are given to an algorithm; the page adds the coding above.

## Depends on

- [The future fragment of TEL◯](future-fragment.md)
- [Models and entailment in TEL◯](tel-next-entailment.md)
- [Linear and semilinear sets of integer vectors](semilinear-sets-of-integer-vectors.md)
- [Temporal atomic query answering](temporal-atomic-query-answering.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [From unary conjunctive grammars to future TEL◯-TBoxes](unary-conjunctive-grammar-to-future-tbox.md)
- [Equivalence to a fixed language, finiteness and regularity of unary conjunctive grammars are undecidable](../../../../../TheoryOfComputation/automata-and-formal-languages/context-free-closure-pumping-and-extensions/conjunctive-grammars-over-a-unary-alphabet/decision-problems-for-unary-conjunctive-grammars.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Parikh image of a language](../../../../../TheoryOfComputation/automata-and-formal-languages/context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/parikh-image.md)

## Expansion

The proof of Theorem 25 (ii) (Section 5.1, p. 6) uses the source's Theorem 7 (p. 3), which it credits to R. J. Parikh, *On context-free languages*, *Journal of the ACM* 13(4), 1966, pp. 570–581, doi:[10.1145/321356.321364](https://doi.org/10.1145/321356.321364), through the consequence that the source draws on the same page: regularity of a unary language is equivalent to semilinearity of its Parikh image. No page states Theorem 7 or this consequence; [Parikh image of a language](../../../../../TheoryOfComputation/automata-and-formal-languages/context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/parikh-image.md) only defines the Parikh image. A good expansion lists under `## Proof depends on` a page for this consequence, from a source that settles it. Theorem 7 is about semilinear subsets of $\mathbb N^n$, while the page asks about [semilinear](semilinear-sets-of-integer-vectors.md) subsets of $\mathbb Z$, with integer offsets and periods, so the expansion also needs a page that relates the two notions for subsets of $\mathbb N$.

## Sources

- C. Bourgaux, A. Gnatenko and M. Thomazo, "Analysing temporal reasoning in description logics using formal grammars", in *ECAI 2025*, Frontiers in Artificial Intelligence and Applications, IOS Press, 2025, doi:[10.3233/FAIA251004](https://doi.org/10.3233/FAIA251004); read in its extended version [arXiv:2508.00575v1](https://arxiv.org/abs/2508.00575v1), whose numbering and page numbers are used: Theorem 25 (ii) and its proof, Section 5.1, p. 6, which reduces the regularity problem of Theorem 9 (iii), p. 3, and uses Theorem 7, p. 3. The authors' extended abstract in *Proceedings of IJCAI 2026*, pp. 8232–8236, doi:[10.24963/ijcai.2026/918](https://doi.org/10.24963/ijcai.2026/918), which assumes throughout that every role name of a TBox is rigid (Section 3, p. 8234), states it for TBoxes without local role names as Theorem 7 (ii), p. 8235.
