# Finite satisfiability of two-variable logic with local percentage quantifiers is undecidable

Finite satisfiability of two-variable first-order logic with local percentage quantifiers, which count the successors of an element along a binary relation, is undecidable.

**Corollary (Bednarczyk, Orłowska, Pacanowska and Tan).** The finite satisfiability problem for [two-variable logic with local percentage quantifiers](two-variable-logic-with-local-percentage-quantifiers.md) $\mathrm{FO}^2_{\mathrm{loc}\%}$ is undecidable: the predicate "$\varphi$ is finitely satisfiable" on the formulas $\varphi$ of $\mathrm{FO}^2_{\mathrm{loc}\%}$ is not [decidable by a multi-stack machine](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md).

The page assumes that the signature has unary predicate symbols $P_0, P_1, \dots$ and binary predicate symbols $Q_0, Q_1, \dots$, with equality, that a rational number $q$ is given by a pair of integers, and that formulas are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula and, if it does, the formula.

## Remarks

The statement is Corollary 7 of the source (p. 36:8). The source fixes no signature and no coding; the page adds them.

The source's claims beyond the statement above. The full version, an unrefereed preprint, observes for Corollary 7 that $U^{\mathcal M}$ must be the universal relation; as the models it considers give each element finitely many $U^{\mathcal M}$-successors, the domain is then finite, so in the local case too general and finite satisfiability coincide (Appendix C, pp. 18–19).

## Depends on

- [Two-variable logic with local percentage quantifiers](two-variable-logic-with-local-percentage-quantifiers.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The simpler Hilbert's tenth problem SHTP is undecidable](simpler-hilbert-s-tenth-problem-is-undecidable.md)
- [An input of SHTP has a solution exactly when its reduction sentence has a finite model](reduction-from-shtp/solvable-iff-reduction-sentence-finitely-satisfiable.md)
- [The local translation of the reduction sentence has a finite model exactly when the reduction sentence does](reduction-from-shtp/local-translation-of-the-reduction-sentence.md)
- [Mapping reductions are computed by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- B. Bednarczyk, M. Orłowska, A. Pacanowska and T. Tan, "On Classical Decidable Logics Extended with Percentage Quantifiers and Arithmetics", in M. Bojańczyk and C. Chekuri (eds.), *41st IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2021)*, Leibniz International Proceedings in Informatics 213, Schloss Dagstuhl – Leibniz-Zentrum für Informatik, 2021, article 36, [doi:10.4230/LIPIcs.FSTTCS.2021.36](https://doi.org/10.4230/LIPIcs.FSTTCS.2021.36) (open access, CC BY 4.0); read in the published PDF, whose page numbers are used: Section 3.1.2, Corollary 7, p. 36:8.
- The full version of the same paper, arXiv:2106.15250v2 (3 October 2021), <https://arxiv.org/abs/2106.15250v2>, an unrefereed preprint, cited by PDF page: Appendix C, pp. 18–19.
