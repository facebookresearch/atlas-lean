# The simpler Hilbert's tenth problem SHTP is undecidable

No multi-stack machine decides whether an input of SHTP, a finite system of equations $u = 1$, $u = v + w$ and $u = v \cdot w$ in pairwise distinct variables, has a solution in the natural numbers.

Let $\mathbb N = \{0, 1, 2, \dots\}$. The predicate *$\varepsilon$ has a solution over $\mathbb N$* on the inputs $\varepsilon$ of [SHTP](simpler-hilbert-s-tenth-problem.md) is not [decidable by a multi-stack machine](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md).

The page assumes that inputs are coded by natural numbers through a coding computable in both directions, as on the SHTP page.

## Remarks

The statement is the remark that ends the reduction paragraph of Section 3.1 of the source: by that reduction, SHTP is undecidable (p. 36:6). The reduction starts from the undecidability of Hilbert's tenth problem over $\mathbb N$, which the source attributes to its reference [22], Yu. V. Matiyasevich, *Hilbert's Tenth Problem*, MIT Press, 1993 (pp. 36:6 and 36:15). The source fixes no coding and does not say which model of computation it means; the page adds the coding and reads undecidable as not decidable by a multi-stack machine.

## Depends on

- [The simpler Hilbert's tenth problem SHTP](simpler-hilbert-s-tenth-problem.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Every polynomial equation reduces to an input of SHTP with the same solvability over ℕ](polynomial-equations-reduce-to-shtp.md)
- [Hilbert's tenth problem over the natural numbers is undecidable with nine unknowns](../../../../../NumberTheory/diophantine-equations/undecidable-diophantine-problems-over-the-integers/h10-over-n-with-nine-unknowns.md)
- [Mapping reductions are computed by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- B. Bednarczyk, M. Orłowska, A. Pacanowska and T. Tan, "On Classical Decidable Logics Extended with Percentage Quantifiers and Arithmetics", in M. Bojańczyk and C. Chekuri (eds.), *41st IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2021)*, Leibniz International Proceedings in Informatics 213, Schloss Dagstuhl – Leibniz-Zentrum für Informatik, 2021, article 36, [doi:10.4230/LIPIcs.FSTTCS.2021.36](https://doi.org/10.4230/LIPIcs.FSTTCS.2021.36) (open access, CC BY 4.0); read in the published PDF, whose page numbers are used: Section 3.1, the paragraph before Definition 2, p. 36:6, and the reference list, p. 36:15.
