# With three agents, the valid formulas of APALC, GALC and CALC are neither recursively enumerable nor co-recursively enumerable

Take the logics APALC, GALC and CALC of the page on [quantified public announcement logics with common knowledge](../quantified-announcement-logics-with-common.md) ([APALC](../apalc.md), [GALC](../galc.md) and [CALC](../calc.md)) over a set of three agents and the propositional variables $x_0, x_1, x_2, \dots$, one for each natural number. For each of the three logics, the set of codes of its valid formulas, those true at every state of every model in which every agent's relation is an equivalence relation, is neither [recognizable](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-recognizable.md) nor [co-recognizable](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-co-recognizable.md) by a multi-stack machine: it is neither recursively enumerable nor co-recursively enumerable.

The page assumes, as the page on the [$\Sigma^1_1$-hardness of satisfiability](qpalc-satisfiability-is-sigma-1-1-hard.md) does, that the set of agents has exactly three elements and that formulas are coded by natural numbers through a Gödel numbering computable in both directions.

## Remarks

The statement is Corollary 1 of the source (Section 3.2, p. 269). The paragraph before it says that the $\Sigma^1_1$-hardness of the satisfiability problems, together with the fact that $\Sigma^1_1$ properly contains the class of co-recursively enumerable problems, which it cites to its reference [23, Chapter 4], makes the sets of valid formulas of the logics not recursively enumerable, and hence the logics not finitely axiomatisable (p. 269). It does not fix the number of agents, the set of variables or a coding of formulas; the page adds all three.

The source's claims beyond the statement above. Corollary 2 of the source states that QPALCs have no finitary axiomatisations (Section 3.2, p. 269), and Table 1 marks a finitary axiomatisation as ruled out by Corollary 2 for each of APALC, GALC and CALC (Section 4, p. 270). The source does not define a finitary axiomatisation.

## Depends on

- [Quantified public announcement logics with common knowledge](../quantified-announcement-logics-with-common.md)
- [APALC](../apalc.md)
- [GALC](../galc.md)
- [CALC](../calc.md)
- [Recognizability by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Co-recognizability by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-co-recognizable.md)

## Proof depends on

- [Satisfiability of APALC, GALC and CALC with three agents is Σ¹₁-hard](qpalc-satisfiability-is-sigma-1-1-hard.md)
- [Recognizability transfers along mapping reductions](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-recognizable-of-many-one-reducible.md)

## Expansion

The source derives the corollary from its Theorem 2 and the fact, cited to P. Odifreddi, *Classical Recursion Theory*, Chapter 4, that the class $\Sigma^1_1$ properly contains the class of co-recursively enumerable problems (p. 269). No page states that fact, nor that $\Sigma^1_1$ contains a problem that is not recursively enumerable, which the second half of the corollary uses and the source leaves implicit. A good expansion states both on pages of their own.

Leads: [the halting problem is not co-recognizable by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/not-tm2-co-recognizable-halting.md), [the complement of the halting set is not many-one reducible to it](../../../../../TheoryOfComputation/models-of-computation-and-computability/degrees-and-hierarchies/turing-reducibility/not-many-one-reducible-not-halting.md), [a predicate is recognizable iff it many-one reduces to the halting set](../../../../../TheoryOfComputation/models-of-computation-and-computability/degrees-and-hierarchies/completeness-of-the-halting-set/re-pred-iff-many-one-reducible-halting-s.md), [$\Sigma_1$ is the class of recursively enumerable predicates](../../../../../TheoryOfComputation/models-of-computation-and-computability/degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md), and the pages on [the analytical class $\Sigma^1_1$](../../../../../TheoryOfComputation/models-of-computation-and-computability/degrees-and-hierarchies/analytical-hierarchy/analytical-class-sigma-1-1.md) and the [analytical hierarchy](../../../../../TheoryOfComputation/models-of-computation-and-computability/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md).

## Sources

- R. Galimullin and L. B. Kuijer, "Satisfiability of arbitrary public announcement logic with common knowledge is Σ¹₁-hard", in *Proceedings of the Conference on Theoretical Aspects of Rationality and Knowledge (TARK 2023)*, Electronic Proceedings in Theoretical Computer Science 379, 2023, pp. 260–271, <https://doi.org/10.4204/EPTCS.379.21>; read as arXiv:2307.05060v1, <https://arxiv.org/abs/2307.05060v1>, the published typeset version with the proceedings' page numbers: Section 3.2, Corollaries 1 and 2 and the paragraph before them, p. 269, and Section 4, Table 1, p. 270.
