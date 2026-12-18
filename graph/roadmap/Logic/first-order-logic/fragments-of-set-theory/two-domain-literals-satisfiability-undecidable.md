# Satisfiability of normalized $\forall^{\pi}_{0,2}$-conjunctions with two domain literals is undecidable

**Theorem (Cantone and Longo).** The satisfiability problem for the class [$\forall^{\pi+2\mathrm{dom}}_{0,2}$](two-domain-literal-conjunctions.md) is undecidable: no algorithm decides, for a formula $\varphi \wedge x_1 \subseteq \mathrm{dom}(f_1) \wedge x_2 \subseteq \mathrm{dom}(f_2)$ with $\varphi$ a [normalized $\forall^{\pi}_{0,2}$-conjunction](normalized-conjunction.md), $x_1, x_2$ set variables and $f_1, f_2$ map variables, whether some [pair-aware interpretation](pair-aware-interpretation.md) $I$ satisfies $\varphi$, $I x_1 \subseteq I(\mathrm{dom}(f_1))$ and $I x_2 \subseteq I(\mathrm{dom}(f_2))$, where $I(\mathrm{dom}(f)) = \{u : \pi^I(u, v) \in I f \text{ for some } v\}$.

The page assumes that the set variables are $s_0, s_1, s_2, \ldots$ and the map variables are $m_0, m_1, m_2, \ldots$, and that the formulas of $\forall^{\pi+2\mathrm{dom}}_{0,2}$ are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula of the class and, if it does, the formula. Undecidable means that the predicate "$\psi$ is satisfiable" on the formulas $\psi$ of $\forall^{\pi+2\mathrm{dom}}_{0,2}$ is not [decidable by a multi-stack machine](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source's claims beyond the statement above. The statement is the source's Theorem 2 (p. 234), for its satisfiability problem, the question whether an algorithm can tell of each formula whether it is satisfiable (p. 228). The source proves it by a reduction from the domino problem, the question whether the quadrant $\mathbb N \times \mathbb N$ can be tiled under finitely many constraints, which it calls a well-known undecidable problem and for which it cites [2], R. Berger, *The undecidability of the domino problem*, Memoirs of the American Mathematical Society 66, 1966, and [3], E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Springer, 1997 (p. 232). The source uses two disjoint infinite sets of variables, one for sets and one for maps (p. 225), and fixes no coding of formulas. The page adds the variables $s_0, s_1, \ldots$ and $m_0, m_1, \ldots$ and the coding.

## Depends on

- [Normalized $\forall^{\pi}_{0,2}$-conjunctions with two domain literals](two-domain-literal-conjunctions.md)
- [Normalized $\forall^{\pi}_{0,2}$-conjunctions](normalized-conjunction.md)
- [Pair-aware interpretations of set and map variables](pair-aware-interpretation.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A domino system has a compatible tiling iff its formula is satisfiable](domino-tiling-iff-formula-satisfiable.md)
- [The formula of a domino system expands into a formula with two domain literals](formula-of-a-domino-system-expands-to-two-domain-literals.md)
- [Quadrant tiling is undecidable](../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-is-undecidable.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- D. Cantone and C. Longo, "A decidable quantified fragment of set theory with ordered pairs and some undecidable extensions", in M. Faella and A. Murano (eds.), *Games, Automata, Logics and Formal Verification (GandALF 2012)*, Electronic Proceedings in Theoretical Computer Science 96, 2012, pp. 224–237, <https://doi.org/10.4204/EPTCS.96.17> (CC BY), read in arXiv:1210.2461v1, the copy EPTCS deposited, with its published page numbers: §5, Theorem 2 and its proof, pp. 232–235; §3, p. 228 (the satisfiability problem).
