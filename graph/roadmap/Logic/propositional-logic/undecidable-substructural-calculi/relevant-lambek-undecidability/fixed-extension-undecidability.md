# A fixed Buszkowski rule extension has undecidable derivability

**Theorem (Kanovich, Kuznetsov and Scedrov).** There is a finite set $\mathcal R_0$ of [Buszkowski rules](buszkowski-rule-extensions.md) such that derivability in $\mathbf{L}^*+\mathcal R_0$ is undecidable. The same holds for $\mathbf{L}^*_{/}+\mathcal R_0$. The rule set is fixed, not part of the input; the input is a sequent in the corresponding language.

## Depends on

- [Lambek calculi extended by Buszkowski rules](buszkowski-rule-extensions.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Buszkowski rule extensions describe recursively enumerable languages](recursively-enumerable-languages.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The source applies the language representation theorem to an undecidable recursively enumerable language and uses no left division in the construction. The mapping-reduction step uses the decidability transfer linked above. The remaining prerequisite is a page stating that an undecidable recursively enumerable language over a finite alphabet exists with the empty word excluded. The existing [recognizability](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-recognizable-halting.md) and [undecidability](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md) results for fixed-input halting are stated for partial recursive codes.

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, "Undecidability of the Lambek calculus with a relevant modality", *Formal Grammar 2015/2016*, LNCS 9804, 240–256, 2016, [doi:10.1007/978-3-662-53042-9_14](https://doi.org/10.1007/978-3-662-53042-9_14). Authors' copy [arXiv:1601.06303v4](https://arxiv.org/abs/1601.06303v4), §3, p. 10, Theorem 4, its preceding sentence and the right-division conclusion immediately after it.
