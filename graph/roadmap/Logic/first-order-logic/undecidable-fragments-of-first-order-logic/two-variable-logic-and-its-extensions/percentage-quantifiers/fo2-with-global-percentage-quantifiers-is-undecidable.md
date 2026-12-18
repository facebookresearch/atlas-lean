# Finite satisfiability of two-variable logic with global percentage quantifiers is undecidable

Finite satisfiability of two-variable first-order logic with global percentage quantifiers is undecidable, already for the formulas whose only percentage quantifier is $\exists^{=50\%}$, which says that exactly half of the elements satisfy a formula.

**Theorem (Bednarczyk, Orłowska, Pacanowska and Tan).** The finite satisfiability problem for [two-variable logic with global percentage quantifiers](two-variable-logic-with-global-percentage-quantifiers.md) $\mathrm{FO}^2_{\mathrm{gl}\%}$ is undecidable, and it stays undecidable when $\exists^{=50\%}$ is the only percentage quantifier permitted: the predicate "$\varphi$ is finitely satisfiable" on the formulas $\varphi$ of $\mathrm{FO}^2_{\mathrm{gl}\%}$ in which every percentage quantifier is $\exists^{=50\%}$ is not [decidable by a multi-stack machine](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md), and neither is that predicate on all formulas of $\mathrm{FO}^2_{\mathrm{gl}\%}$.

The page assumes that the signature has unary predicate symbols $P_0, P_1, \dots$ and binary predicate symbols $Q_0, Q_1, \dots$, with equality, that a rational number $q$ is given by a pair of integers, and that formulas are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula and, if it does, the formula.

## Remarks

The statement is Theorem 6 of the source (p. 36:8), which Section 3 announces as the undecidability of finite satisfiability for FO restricted to two variables and extended by percentage quantifiers, adding that the proof uses only $\exists^{=50\%}$ (p. 36:5). The source fixes no signature and no coding; the page adds them.

The source's claims beyond the statement above. The results strengthen the earlier undecidability proofs for $\mathcal{ALCISCC}^{++}$ in its reference [4] and for $\mathrm{FO}^2$ with equicardinality statements, expressed by the Härtig quantifier, in its reference [18], and contrast with two decidable logics: $\mathrm{C}^2$, that is, $\mathrm{FO}^2$ with counting quantifiers (references [17, 23, 26]), and $\mathrm{FO}^2$ with modulo counting and ultimately periodic counting quantifiers (reference [8]) (p. 36:2). Here [4] is F. Baader, B. Bednarczyk and S. Rudolph, *Satisfiability and query answering in description logics with global and local cardinality constraints*, ECAI 2020 (p. 36:14); for $\mathcal{ALCISCC}^{++}$, see [Concept satisfiability in ALCISCC++ is undecidable](../../../../modal-logic/description-logics/description-logics-with-cardinality-constraints/alciscc-concept-satisfiability-undecidable.md); and [18] is E. Grädel, M. Otto and E. Rosen, *Undecidability results on two-variable logics*, Arch. Math. Log., 1999 (p. 36:15); for $\mathrm{C}^2$, see [Two-variable logic and its counting extension](../two-variable-logic-and-its-counting-extension.md). The full version, an unrefereed preprint, adds that its undecidability results for global percentage quantifiers also hold for general satisfiability, since these quantifiers are meaningful only over finite domains and general satisfiability then coincides with finite satisfiability (Appendix C, p. 18).

## Depends on

- [Two-variable logic with global percentage quantifiers](two-variable-logic-with-global-percentage-quantifiers.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The simpler Hilbert's tenth problem SHTP is undecidable](simpler-hilbert-s-tenth-problem-is-undecidable.md)
- [An input of SHTP has a solution exactly when its reduction sentence has a finite model](reduction-from-shtp/solvable-iff-reduction-sentence-finitely-satisfiable.md)
- [Mapping reductions are computed by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- B. Bednarczyk, M. Orłowska, A. Pacanowska and T. Tan, "On Classical Decidable Logics Extended with Percentage Quantifiers and Arithmetics", in M. Bojańczyk and C. Chekuri (eds.), *41st IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2021)*, Leibniz International Proceedings in Informatics 213, Schloss Dagstuhl – Leibniz-Zentrum für Informatik, 2021, article 36, [doi:10.4230/LIPIcs.FSTTCS.2021.36](https://doi.org/10.4230/LIPIcs.FSTTCS.2021.36) (open access, CC BY 4.0); read in the published PDF, whose page numbers are used: Section 1, p. 36:2, Section 3.1, p. 36:5, Theorem 6, p. 36:8, and the reference list, pp. 36:14–36:15.
- The full version of the same paper, arXiv:2106.15250v2 (3 October 2021), <https://arxiv.org/abs/2106.15250v2>, an unrefereed preprint, cited by PDF page: Appendix C, p. 18.
