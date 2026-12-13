# Satisfiability of the ∀□ bundled fragment over constant domain models is undecidable, already with unary predicates

The page assumes that the variables are $v_0, v_1, v_2, \dots$, that the predicate symbols are the unary symbols $P_0, P_1, P_2, \dots$, and that formulas are coded by natural numbers by a bijection computable in both directions. Then the set of formulas of the [∀□ bundled fragment](universal-box-bundled-fragment.md) $\mathsf{B}^{\forall\Box}\text{-}\mathsf{FOML}$ that are [satisfiable over constant domain models](satisfiability-over-constant-domain-models.md) is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source states: "In this section we prove that the satisfiability problem for the $\mathsf{B}^{\forall\Box}$-FOML fragment over the class of constant domain models is undecidable even when the atomic predicates are restricted to be unary." (Section 3, p. 43:5), and "We show that over constant domain models, the satisfiability problem for $\mathsf{B}^{\forall\Box}$-FOML fragment is undecidable over unary predicates." (p. 43:6). The abstract reads: "we show that the predicate logic with the bundle $\forall\Box$ alone is undecidable over constant domain interpretations, even with only monadic predicates" (p. 43:1). The source fixes no coding of formulas and no model of computation; the page adds the assumptions on the symbols and the coding, and reads "undecidable" as not decidable by a multi-stack machine.

## Depends on

- [The ∀□ bundled fragment of first-order modal logic](universal-box-bundled-fragment.md)
- [Validity and satisfiability of B-FOML formulas](satisfiability-over-constant-domain-models.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A prenex sentence over one binary relation is satisfiable iff its translation is constant domain satisfiable](translation-preserves-satisfiability.md)
- [Translation of prenex sentences over one binary relation into the ∀□ bundled fragment](translation-of-prenex-sentences.md)
- [Sentences with one binary relation symbol and no equality are undecidable](../../../first-order-logic/undecidable-prefix-classes/sentences-with-one-binary-relation-are-undecidable.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The source obtains the theorem from Theorem 6 and "We know that FO($R$) satisfiability problem is undecidable [7]." (p. 43:6). Theorem 6 is the page [A prenex sentence over one binary relation is satisfiable iff its translation is constant domain satisfiable](translation-preserves-satisfiability.md), and the second step is the page [Sentences with one binary relation symbol and no equality are undecidable](../../../first-order-logic/undecidable-prefix-classes/sentences-with-one-binary-relation-are-undecidable.md); [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md) carries the undecidability along the map $\alpha \mapsto \varphi_\alpha$ of the [translation](translation-of-prenex-sentences.md). One step has no page, and the source leaves it implicit: that this map is computable under the page's codings, with the binary relation symbol of a sentence of $[\mathrm{all}, (0, 1), (0)]$ renamed to $R$, with $P$ and $Q$ taken to be $P_0$ and $P_1$, and with $z$, $z_1$ and $z_2$ taken to be the first three variables that do not occur in $\alpha$. Lead: the Lean declaration `FirstOrder.Language.PrenexFormula.prefixVocabularyCode` gives structural Gödel codes of prenex sentences, the coding on which the Lean definition `FirstOrder.Language.PrefixVocabularyClass.HasDecidableSatisfiability` of the decision problem of a prefix-vocabulary class rests; its injectivity is the page [Prefix Vocabulary Code injective](../../../first-order-logic/undecidable-prefix-classes/prefix-vocabulary-code-injective-2.md).

## Sources

- A. Padmanabha, R. Ramanujam and Y. Wang, "Bundled fragments of first-order modal logic: (un)decidability", in *38th IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2018)*, LIPIcs 122, 43:1–43:20, 2018, doi:[10.4230/LIPIcs.FSTTCS.2018.43](https://doi.org/10.4230/LIPIcs.FSTTCS.2018.43), read in the publisher's open-access copy, whose page numbers are used: the abstract, p. 43:1, and Section 3, pp. 43:5–43:9 (the claim, the translation of Definition 4 and Theorem 6).
