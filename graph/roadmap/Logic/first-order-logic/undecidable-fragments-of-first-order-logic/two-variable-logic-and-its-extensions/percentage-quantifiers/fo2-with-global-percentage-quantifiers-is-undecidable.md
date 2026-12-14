# Finite satisfiability of two-variable logic with global percentage quantifiers is undecidable

Finite satisfiability of two-variable first-order logic with global percentage quantifiers is undecidable, already for the formulas whose only percentage quantifier is "exactly half of the elements satisfy".

**Theorem (Bednarczyk, Orłowska, Pacanowska and Tan).** The finite satisfiability problem for [two-variable logic with global percentage quantifiers](two-variable-logic-with-global-percentage-quantifiers.md) $\mathrm{FO}^2_{\mathrm{gl}\%}$ is undecidable, even when the only percentage quantifier allowed is $\exists^{=50\%}$: the predicate "$\varphi$ is finitely satisfiable" on the formulas $\varphi$ of $\mathrm{FO}^2_{\mathrm{gl}\%}$ in which every percentage quantifier is $\exists^{=50\%}$ is not [decidable by a multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), and neither is that predicate on all formulas of $\mathrm{FO}^2_{\mathrm{gl}\%}$.

The page assumes that the signature has unary predicate symbols $P_0, P_1, \dots$ and binary predicate symbols $Q_0, Q_1, \dots$, with equality, that a rational number $q$ is given by a pair of integers, and that formulas are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula and, if it does, the formula.

## Remarks

The source states: "**Theorem 6.** *The finite satisfiability problem for $\mathrm{FO}^2_{gl\%}$ is undecidable, even when the only percentage quantifier allowed is $\exists^{=50\%}$.*" (p. 36:8), and "We start by proving that the two-variable fragment of FO extended with percentage quantification has undecidable finite satisfiability problem. Actually, in our proof, we will only use the $\exists^{=50\%}$ quantifier." (p. 36:5). The source fixes no signature and no coding; the page adds them.

The source's claims beyond the statement above. "Our results strengthen the existing undecidability proofs of $\mathcal{ALCISCC}^{++}$ from [4] and of $\mathrm{FO}^2$ with equicardinality statements (implemented via the Härtig quantifier) from [18] and contrast with the decidability of $\mathrm{FO}^2$ with counting quantifiers ($\mathrm{C}^2$) [17, 23, 26] and modulo and ultimately-periodic counting quantifiers [8]." (p. 36:2), where [4] is F. Baader, B. Bednarczyk and S. Rudolph, "Satisfiability and query answering in description logics with global and local cardinality constraints", ECAI 2020 (p. 36:14); for $\mathcal{ALCISCC}^{++}$, see [Concept satisfiability in ALCISCC++ is undecidable](../../../../modal-logic/description-logics/description-logics-with-cardinality-constraints/alciscc-concept-satisfiability-undecidable.md); and [18] is E. Grädel, M. Otto and E. Rosen, "Undecidability results on two-variable logics", *Arch. Math. Log.*, 1999 (p. 36:15); for $\mathrm{C}^2$, see [Two-variable logic and its counting extension](../two-variable-logic-and-its-counting-extension.md). The full version adds: "Since the semantics of global percentage quantifiers only make sense over finite domains, all our undecidability results involving global percentage quantifiers hold also for general satisfiability (*i.e.* general = finite)." (Appendix C, p. 18), an unrefereed preprint.

## Depends on

- [Two-variable logic with global percentage quantifiers](two-variable-logic-with-global-percentage-quantifiers.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The simpler Hilbert's tenth problem SHTP is undecidable](simpler-hilbert-s-tenth-problem-is-undecidable.md)
- [An input of SHTP has a solution exactly when its reduction sentence has a finite model](reduction-from-shtp/solvable-iff-reduction-sentence-finitely-satisfiable.md)
- [Mapping reductions are computed by multi-stack machines](../../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- B. Bednarczyk, M. Orłowska, A. Pacanowska and T. Tan, "On Classical Decidable Logics Extended with Percentage Quantifiers and Arithmetics", in M. Bojańczyk and C. Chekuri (eds.), *41st IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2021)*, Leibniz International Proceedings in Informatics 213, Schloss Dagstuhl – Leibniz-Zentrum für Informatik, 2021, article 36, [doi:10.4230/LIPIcs.FSTTCS.2021.36](https://doi.org/10.4230/LIPIcs.FSTTCS.2021.36) (open access, CC BY 4.0); read in the published PDF, whose page numbers are used: Section 1, p. 36:2, Section 3.1, p. 36:5, Theorem 6, p. 36:8, and the reference list, pp. 36:14–36:15.
- The full version of the same paper, arXiv:2106.15250v2 (3 October 2021), <https://arxiv.org/abs/2106.15250v2>, an unrefereed preprint, cited by PDF page: Appendix C, p. 18.
