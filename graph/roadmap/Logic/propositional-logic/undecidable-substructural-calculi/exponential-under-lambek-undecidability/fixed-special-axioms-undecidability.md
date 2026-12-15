# A fixed set of special non-logical axioms makes right-division Lambek derivability undecidable

There is a set $\mathcal A$ of special non-logical axioms such that derivability in [$\mathbf L_/ + \mathcal A$](lambek-calculus-with-special-non-logical-axioms.md) is not [decidable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Depends on

- [The Lambek calculus with special non-logical axioms](lambek-calculus-with-special-non-logical-axioms.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Lambek grammars with special non-logical axioms generate the languages of generative grammars](special-axiom-grammars-generate-generative-languages.md)

## Expansion

- Prove that every recursively enumerable language without the empty word is the language of an [unrestricted grammar](../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/csgrammar.md) all of whose productions have the form $x \to y_1 y_2$ or $x_1 x_2 \to y$ (used without proof in Kanovich, Kuznetsov and Scedrov, Section 8).
- Prove that some recursively enumerable language is undecidable (used without proof in Kanovich, Kuznetsov and Scedrov, Section 8).

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, "Reconciling Lambek's restriction, cut-elimination and substitution in the presence of exponential modalities", *Journal of Logic and Computation* 30(1):239–256, 2020, <https://doi.org/10.1093/logcom/exaa010>; numbers from arXiv:1608.02254v2, <https://arxiv.org/abs/1608.02254v2>: Section 8 (the paragraph on generative grammars and recursively enumerable languages, and Theorem 10).
