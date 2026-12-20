# Bundled fragments of first-order modal logic

Satisfiability over constant domain models is undecidable for first-order modal formulas in which every quantifier is bundled with a modality as $\forall x \Box$ (dually $\exists x \Diamond$), even with only unary predicates.

- [Formulas of the bundled fragment B-FOML of first-order modal logic](bundled-fragment-formulas.md)
- [The ∀□ bundled fragment of first-order modal logic](universal-box-bundled-fragment.md)
- [Increasing domain models for B-FOML](increasing-domain-models.md)
- [Constant domain models for B-FOML](constant-domain-models.md)
- [Truth of B-FOML formulas in a model](satisfaction-of-bundled-formulas.md)
- [Validity and satisfiability of B-FOML formulas](satisfiability-over-constant-domain-models.md)
- [Translation of prenex sentences over one binary relation into the ∀□ bundled fragment](translation-of-prenex-sentences.md)
- [A prenex sentence over one binary relation is satisfiable iff its translation is constant domain satisfiable](translation-preserves-satisfiability.md)
- [Satisfiability of the ∀□ bundled fragment over constant domain models is undecidable, already with unary predicates](universal-box-fragment-undecidable-over-constant-domains.md)

The proof reduces satisfiability of first-order sentences over a single binary predicate $R$, without equality. An atom $R(x, y)$ is translated as $\exists z \Diamond (P(x) \wedge Q(y))$ with a fresh variable $z$ and two unary predicates $P$ and $Q$; the translation of a prenex sentence is conjoined with sentences that use the $\forall \Box$ bundle and the constant domain so that $R$ gets one and the same interpretation at every world of the relevant modal depth. The same paper shows that satisfiability is decidable, and PSPACE-complete, for the $\exists \Box$ bundled fragment over constant domain models (Corollary 11) and for the whole bundled fragment over increasing domain models (Corollary 9).

## Sources

A. Padmanabha, R. Ramanujam and Y. Wang, "Bundled fragments of first-order modal logic: (un)decidability", in *38th IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2018)*, LIPIcs 122, 43:1–43:20, 2018, doi:[10.4230/LIPIcs.FSTTCS.2018.43](https://doi.org/10.4230/LIPIcs.FSTTCS.2018.43), read in the publisher's open-access copy, whose numbering and page numbers are used: Definitions 1 to 3, pp. 43:4–43:5; Section 3, Definition 4 and Theorem 6, pp. 43:5–43:9; and Corollaries 9 and 11, pp. 43:14–43:15. The preprint arXiv:1803.10508v1 numbers the syntax and the models as Definitions 2.1 and 2.2, the reduction as Theorem 3.1 and the two decidability results as Corollaries 4.3 and 4.6, and writes the fragment as $\mathrm{BFOML}^{\exists\Diamond}$.
