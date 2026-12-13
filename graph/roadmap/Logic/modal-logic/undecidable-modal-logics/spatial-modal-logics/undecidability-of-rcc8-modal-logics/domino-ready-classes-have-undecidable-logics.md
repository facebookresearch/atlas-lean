# The logic of a class of region structures with a domino-ready member is undecidable

Let $\mathcal{S} \subseteq \mathcal{RS}$ be a class of [general region structures](general-region-structures.md) of which some member is [domino ready](domino-ready-region-structures.md). Then the logic $L_{\mathrm{RCC8}}(\mathcal{S})$ of the [modal logics of topological relations](../modal-logics-of-topological-relations.md) is undecidable: membership of a formula of $\mathcal{L}_{\mathrm{RCC8}}$ in $L_{\mathrm{RCC8}}(\mathcal{S})$ is not [decidable by a multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

The page assumes that the formulas of $\mathcal{L}_{\mathrm{RCC8}}$, over the variables $p_1, p_2, \dots$, are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula and, if it does, the formula.

## Remarks

The source states: "Theorem 11. Let $\mathcal{S} \subseteq \mathcal{RS}$ such that some $\mathfrak{R} \in \mathcal{S}$ is domino ready. Then $L_{\mathsf{RCC8}}(\mathcal{S})$ is undecidable." (p. 20), after "We have thus proved the following theorem." (p. 20), and says that the proof "is by reduction of the domino problem that requires tiling of the first quadrant of the plane to the satisfiability of $\mathcal{L}_{\mathsf{RCC8}}$ formulas." (p. 13). It defines neither a coding of formulas nor undecidability; the page adds the coding and the reading of undecidability above.

The source's claims beyond the statement above. "For example, region structures that are obtained by choosing all closed circles or ellipses as regions are easily seen to be domino ready, but they do not satisfy the condition from Theorem 5." (p. 21).

## Depends on

- [General region structures](general-region-structures.md)
- [Domino-ready region structures](domino-ready-region-structures.md)
- [Modal logics of topological relations](../modal-logics-of-topological-relations.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The reduction formula of a domino system](domino-reduction-formula.md)
- [A satisfiable reduction formula gives a tiling of the quadrant](satisfiable-reduction-formula-gives-tiling.md)
- [A tiling of the quadrant makes the reduction formula satisfiable on a domino-ready structure](domino-ready-structures-satisfy-reduction-formula.md)
- [Quadrant tiling is undecidable](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-is-undecidable.md)
- [Decidability by multi-stack machines is closed under complement](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)
- [Mapping reductions are computed by multi-stack machines](../../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- C. Lutz and F. Wolter, "Modal logics of topological relations", *Logical Methods in Computer Science* 2(2), Paper 5, pp. 1–41, 2006, doi:10.2168/LMCS-2(2:5)2006; read as [arXiv:cs/0605064v2](https://arxiv.org/abs/cs/0605064v2), the journal's typeset article with its page numbers: Section 5, p. 13 (the reduction), Theorem 11, p. 20, and p. 21 (circles and ellipses).
