# Finite satisfiability of the three-variable guarded fragment with local percentage quantifiers is undecidable

Finite satisfiability becomes undecidable when the guarded fragment, already with three variables, is extended by local percentage quantifiers, which count the successors of an element along a binary relation.

**Theorem (Bednarczyk, Orłowska, Pacanowska and Tan).** The finite satisfiability problem for the [guarded fragment with local percentage quantifiers](guarded-fragment-with-local-percentage-quantifiers.md) $\mathrm{GF}_{\mathrm{loc}\%}$ is undecidable, and so is the finite satisfiability problem for its three-variable fragment $\mathrm{GF}^3_{\mathrm{loc}\%}$: the predicate "$\varphi$ is finitely satisfiable" on the sentences $\varphi$ of $\mathrm{GF}^3_{\mathrm{loc}\%}$ is not [decidable by a multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), and neither is it on the sentences of $\mathrm{GF}_{\mathrm{loc}\%}$.

The page assumes a relational signature with countably many relation symbols of each arity, ternary ones included, with equality, that a rational number $q$ is given by a pair of integers, and that sentences are coded by natural numbers through a coding computable in both directions.

## Remarks

The statement is Theorem 9 of the source (Section 3.2, p. 36:9); the source notes in Section 1 that, for GF extended with percentage quantifiers, undecidability already holds for the three-variable fragment $\mathrm{GF}^3$ (p. 36:2). The source's structures have finite universes and purely relational signatures, without constants or function symbols, of arity at most $2$, equality included (pp. 36:2–36:3); the page reads Theorem 9 over signatures with relation symbols of every arity, as the reduction from $\mathrm{GF}^3$ with one functional relation needs, and adds the coding. Over signatures of arity at most $2$ the statement would conflict with the source's Theorem 10, cited below; issue #52553 records the argument.

The source's claims beyond the statement above. Its proof technique does not carry over to $\mathrm{GF}^2$, since $\mathrm{GF}^2$ with counting is decidable, by its reference [27] (p. 36:9), where $\mathrm{GF}^2$ is the [two-variable guarded fragment](../../guarded-and-fluted-fragments/two-variable-guarded-fragment.md); its Theorem 10 (Section 4, p. 36:9) says that finite satisfiability of $\mathrm{GF}^2_{pres}$ is decidable, where $\mathrm{GF}^2_{pres}$ is the two-variable guarded fragment with local Presburger quantifiers $\sum_{i=1}^n \lambda_i \cdot \#^{r_i}_y[\varphi_i(x, y)] \circledast \delta$ (pp. 36:3–36:4); and local percentage quantifiers are expressible by Presburger quantifiers (p. 36:3).

## Depends on

- [Guarded fragment with local percentage quantifiers](guarded-fragment-with-local-percentage-quantifiers.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The three-variable guarded fragment with one functional relation is undecidable](../../guarded-and-fluted-fragments/three-variable-guarded-fragment-with-one.md)
- [Guarded bisimulation](../../guarded-and-fluted-fragments/guarded-bisimulation.md)
- [Guarded formulas are invariant under guarded bisimulation](../../guarded-and-fluted-fragments/guarded-bisimulation-invariance.md)
- [The functionality sentence forces its relation F to be a partial function](functionality-sentence-forces-a-partial-function.md)
- [In a structure with at least two elements, every partial function extends to a model of the functionality sentence](partial-functions-extend-to-models-of-the-functionality-sentence.md)
- [Mapping reductions are computed by multi-stack machines](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The source reduces finite satisfiability of $\mathrm{GF}^3$ with one functional relation $F$ to finite satisfiability of $\mathrm{GF}^3_{\mathrm{loc}\%}$ by adding [the functionality sentence](functionality-sentence.md) $\varphi_{\mathrm{func}}$, with fresh binary symbols $R$ and $H$, to a sentence (p. 36:9; full version, Appendix B.7, p. 18). One direction is the lemma that every finite model of $\varphi_{\mathrm{func}}$ makes $F$ a partial function. For the other, the source's Lemma 17 claims that every finite structure in which $F$ is a partial function extends to a model of $\varphi_{\mathrm{func}}$; its proof uses a second element, an arbitrary $b \neq a$, and issue #52553 gives a one-element structure in which $F$ is a partial function and which has no such extension. [Guarded bisimulation](../../guarded-and-fluted-fragments/guarded-bisimulation.md) and [guarded bisimulation invariance](../../guarded-and-fluted-fragments/guarded-bisimulation-invariance.md) are on the pages linked above. The one remaining step is that every finitely satisfiable sentence of $\mathrm{GF}^3$ with one functional relation has a finite model with at least two elements (for instance, that the disjoint union of two copies of a finite model is guarded bisimilar to it, with $F$ still a partial function, so guarded bisimulation invariance yields a finite model with at least two elements), or alternatively that the reduction first decides whether a sentence has a one-element model (which needs decidability of truth in a given finite structure). That remaining step still needs a settled source (with a page listed under `## Proof depends on`) or its own Lean proof before this node can be retired.

## Sources

- B. Bednarczyk, M. Orłowska, A. Pacanowska and T. Tan, "On Classical Decidable Logics Extended with Percentage Quantifiers and Arithmetics", in M. Bojańczyk and C. Chekuri (eds.), *41st IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2021)*, Leibniz International Proceedings in Informatics 213, Schloss Dagstuhl – Leibniz-Zentrum für Informatik, 2021, article 36, [doi:10.4230/LIPIcs.FSTTCS.2021.36](https://doi.org/10.4230/LIPIcs.FSTTCS.2021.36) (open access, CC BY 4.0); read in the published PDF, whose page numbers are used: Section 1, p. 36:2, Section 2, pp. 36:2–36:3, Sections 2.2 and 2.3, pp. 36:3–36:4, Section 3.2, Theorem 9 and its proof sketch, p. 36:9, and Section 4, Theorem 10, p. 36:9.
- The full version of the same paper, arXiv:2106.15250v2 (3 October 2021), <https://arxiv.org/abs/2106.15250v2>, an unrefereed preprint, cited by PDF page: Appendix B.7, Lemmas 16 and 17, p. 18.
