# A fixed Buszkowski rule extension has undecidable derivability

**Theorem (Kanovich, Kuznetsov and Scedrov).** There is a finite set $\mathcal R_0$ of [Buszkowski rules](buszkowski-rule-extensions.md) such that derivability in $\mathbf{L}^*+\mathcal R_0$ is undecidable. The same holds for $\mathbf{L}^*_{/}+\mathcal R_0$. The rule set is fixed, not part of the input; the input is a sequent in the corresponding language.

## Depends on

- [Lambek calculi extended by Buszkowski rules](buszkowski-rule-extensions.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Buszkowski rule extensions describe recursively enumerable languages](recursively-enumerable-languages.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Atomic sequents in Buszkowski extensions need no division rules](atomic-sequents-need-no-division.md)

## Expansion

The language representation theorem fixes the finite rule set and the primitive succedent once the language is chosen. It then reduces word membership to derivability by putting the letters of the input word, in order, in the antecedent (§3, Theorem 3, pp. 6–7, and Theorem 4, p. 10). The [atomic-sequent lemma](atomic-sequents-need-no-division.md) shows that the same test works in the right-division fragment with the same rules (§3, pp. 8, 10). The remaining prerequisite is an undecidable recursively enumerable language over a finite alphabet that omits the empty word: the fixed-input halting results give [recognizability](../../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-recognizable-halting.md) and [undecidability](../../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md) for partial recursive codes, not for words in that form.

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, "Undecidability of the Lambek calculus with a relevant modality", *Formal Grammar 2015/2016*, LNCS 9804, 240–256, 2016, [doi:10.1007/978-3-662-53042-9_14](https://doi.org/10.1007/978-3-662-53042-9_14). Authors' copy [arXiv:1601.06303v4](https://arxiv.org/abs/1601.06303v4), §3, p. 10, Theorem 4, its preceding sentence and the right-division conclusion immediately after it.
