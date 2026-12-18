# Satisfiability of APALC, GALC and CALC with three agents is Σ¹₁-hard

Take the logics APALC, GALC and CALC of the page on [quantified public announcement logics with common knowledge](../quantified-announcement-logics-with-common.md) ([APALC](../apalc.md), [GALC](../galc.md) and [CALC](../calc.md)) over a set of three agents and the propositional variables $x_0, x_1, x_2, \dots$, one for each natural number. For each of the three logics, the set of codes of its satisfiable formulas, those true at some state of some model in which every agent's relation is an equivalence relation, is [$\Sigma^1_1$-hard under many-one reductions](../../../../../TheoryOfComputation/models-of-computation-and-computability/degrees-and-hierarchies/analytical-hierarchy/analytical-class-sigma-1-1.md): every problem in $\Sigma^1_1$ many-one reduces to it.

The page assumes that the set of agents has exactly three elements, the agents $h$, $v$ and $s$ of the source's construction, and that formulas are coded by natural numbers through a Gödel numbering that is computable in both directions: the code of $x_i$ is computable from $i$; the code of a formula is computable from its main connective, with its agent or group, and the codes of its parts; and from a number one can compute whether it codes a formula and, if so, its main connective, with its agent or group, or which variable it is, and the codes of its parts.

## Remarks

The statement is Theorem 2 of the source, which says that satisfiability is $\Sigma^1_1$-hard for each of the QPALCs (Section 3.2, p. 269), the source's collective name for APALC, GALC and CALC, the extensions of APAL, GAL and CAL by common knowledge (Section 1, p. 261). The source works with a finite set $A$ of agents and a countable set $P$ of propositional variables (Section 2, p. 262), and its construction needs three agents (Section 3.1, p. 264). It does not fix the number of agents, the set of variables or a coding of formulas, and does not say which reductions its hardness is under; the page adds all three, and reads $\Sigma^1_1$-hard as hardness under many-one reductions.

## Depends on

- [Quantified public announcement logics with common knowledge](../quantified-announcement-logics-with-common.md)
- [APALC](../apalc.md)
- [GALC](../galc.md)
- [CALC](../calc.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../../TheoryOfComputation/models-of-computation-and-computability/degrees-and-hierarchies/analytical-hierarchy/analytical-class-sigma-1-1.md)

## Proof depends on

- [A tiling with the designated tile infinitely often and only in the first column exists exactly when an APALC formula is satisfiable](recurring-tiling-iff-apalc-satisfiability.md)
- [The recurring tiling problem for the quadrant is Σ¹₁-complete](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/recurring-quadrant-tiling-is-sigma-1-1-complete.md)

## Expansion

The source obtains the theorem from its Theorem 1 and from the fact that the recurring tiling problem is $\Sigma^1_1$-complete, which it cites to its reference [18], D. Harel, *Journal of the ACM* 33 (1986) (p. 269). Four steps have no page:

- The $\Sigma^1_1$-hardness of the recurring tiling problem restricted to tilings that place the designated tile in the first column only, the form that Theorem 1 reduces. The source asserts that this restriction loses no generality (p. 263) and gives no reduction to it.
- The versions of Lemmas 1 and 2 and of Theorem 1 for GALC and CALC, with $[!]$ replaced by $[\{h, v, s\}]$ and $[\langle\{h, v, s\}\rangle]$ and PALC by $\mathrm{PALC}^{\{h,v,s\}}$, which the source claims in one sentence (p. 269). Claims 1 and 2 of the proof of Lemma 2 announce formulas $\mathsf{centre} \to \Diamond_s\chi$ (p. 267), which are not of the form $\bigwedge_{i \in G}\Box_i\psi_i$ that group announcements take (p. 262), and the source does not give the announcements that replace them.
- The computability of the map from instances to the codes of the formulas of Theorem 1, with the grid formula's variables taken as distinct members of $x_0, x_1, \dots$, which the source leaves implicit.
- The composition of two many-one reductions, which the source leaves implicit.

## Sources

- R. Galimullin and L. B. Kuijer, "Satisfiability of arbitrary public announcement logic with common knowledge is Σ¹₁-hard", in *Proceedings of the Conference on Theoretical Aspects of Rationality and Knowledge (TARK 2023)*, Electronic Proceedings in Theoretical Computer Science 379, 2023, pp. 260–271, <https://doi.org/10.4204/EPTCS.379.21>; read as arXiv:2307.05060v1, <https://arxiv.org/abs/2307.05060v1>, the published typeset version with the proceedings' page numbers: Section 1, p. 261; Section 2, p. 262; Section 3, pp. 263–269 (Theorem 2, p. 269).
