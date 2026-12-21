# The temporal description logic TEL◯

The temporal description logic TEL◯ combines the lightweight description logic EL with the LTL next and previous operators over the integers, with rigid and local roles. Answering atomic queries over its temporal knowledge bases is undecidable; for its future fragment, with time offsets and timestamps written in unary, it is in polynomial time.

- [TBoxes of the temporal description logic TEL◯](tel-next-tbox.md)
- [The future fragment of TEL◯](future-fragment.md)
- [Temporal ABoxes](temporal-abox.md)
- [Interpretations of TEL◯](tel-next-interpretation.md)
- [Models and entailment in TEL◯](tel-next-entailment.md)
- [TEL◯ with rigid concept names](rigid-concept-names.md)
- [Derivations from TEL◯ knowledge bases](tel-next-derivation.md)
- [Entailment in TEL◯ coincides with derivability](entailment-iff-derivable.md)
- [Temporal atomic query answering](temporal-atomic-query-answering.md)
- [Linear and semilinear sets of integer vectors](semilinear-sets-of-integer-vectors.md)
- [Ultimately periodic TEL◯-TBoxes](ultimately-periodic-tbox.md)
- [From future TEL◯-TBoxes to unary conjunctive grammars](future-tbox-to-unary-conjunctive-grammar.md)
- [From unary conjunctive grammars to future TEL◯-TBoxes](unary-conjunctive-grammar-to-future-tbox.md)
- [The set of powers of four is not a semilinear subset of the integers](powers-of-four-not-semilinear.md)
- [Some TBox of the future fragment of TEL◯ is not ultimately periodic](future-tel-next-tbox-not-ultimately-periodic.md)
- [Semilinearity of the entailed time shifts of future TEL◯-TBoxes is undecidable](semilinearity-of-entailed-shifts-is-undecidable.md)
- [Atomic query answering with TEL◯-TBoxes is undecidable](atomic-query-answering-is-undecidable.md)
- [Atomic query answering in future TEL◯ with rigid concept names is undecidable](future-rigid-atomic-query-answering-is-undecidable.md)
- [Atomic query answering in future TEL◯ is PTIME-complete](future-atomic-query-answering-is-ptime-complete.md)

Bourgaux, Gnatenko and Thomazo translate TBoxes of the future fragment into unary conjunctive grammars and back, so that the time shifts $n$ with $\mathcal T \models A \sqsubseteq \bigcirc^n B$ form the language of a nonterminal. Emptiness and regularity of unary conjunctive languages, which Jeż and Okhotin proved undecidable, then reduce to atomic query answering, whose decidability Gutiérrez-Basulto, Jung and Kontchakov left open when they introduced the logic, and to the semilinearity of these sets. Undecidability in combined complexity does not settle data complexity.

## Sources

C. Bourgaux, A. Gnatenko and M. Thomazo, "Analysing temporal reasoning in description logics using formal grammars", in *ECAI 2025*, Frontiers in Artificial Intelligence and Applications, IOS Press, 2025, doi:[10.3233/FAIA251004](https://doi.org/10.3233/FAIA251004) (the publisher record gives no volume or pages); read in its extended version [arXiv:2508.00575v1](https://arxiv.org/abs/2508.00575v1), whose numbering is used: the syntax and semantics of TEL◯ in Section 2.1, Theorem 9 (Jeż and Okhotin), Theorems 10 and 14, and Theorems 25, 26 and 27.

C. Bourgaux, A. Gnatenko and M. Thomazo, "Analysing temporal reasoning in description logics using formal grammars (IJCAI extended abstract)", in *Proceedings of the Thirty-Fifth International Joint Conference on Artificial Intelligence (IJCAI 2026)*, pp. 8232–8236, doi:[10.24963/ijcai.2026/918](https://doi.org/10.24963/ijcai.2026/918).

V. Gutiérrez-Basulto, J. C. Jung and R. Kontchakov, "Temporalized EL ontologies for accessing temporal data: complexity of atomic queries", in *Proceedings of the Twenty-Fifth International Joint Conference on Artificial Intelligence (IJCAI 2016)*, pp. 1102–1107, 2016, the source's reference [27], which introduced the logic.
