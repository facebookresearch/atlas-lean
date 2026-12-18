# Satisfiability of normalized $\forall^{\pi}_{0,2}$-conjunctions with two composition literals is undecidable

**Theorem (Cantone and Longo).** The satisfiability problem for normalized $\forall^{\pi}_{0,2}$-conjunctions extended with two composition literals is undecidable: no algorithm decides, for a formula $\varphi \wedge h_1 \subseteq f_1 \circ g_1 \wedge h_2 \subseteq f_2 \circ g_2$ with $\varphi$ a [normalized $\forall^{\pi}_{0,2}$-conjunction](normalized-conjunction.md) and $f_1, g_1, h_1, f_2, g_2, h_2$ map variables, not necessarily distinct, whether some [pair-aware interpretation](pair-aware-interpretation.md) $I$ satisfies $\varphi$ and $I h_i \subseteq I(f_i \circ g_i)$ for $i = 1, 2$, where $I(f \circ g) = \{\pi^I(u, w) : \pi^I(u, v) \in I f \text{ and } \pi^I(v, w) \in I g \text{ for some } v\}$.

The page assumes that the set variables are $s_0, s_1, s_2, \ldots$ and the map variables are $m_0, m_1, m_2, \ldots$, and that these formulas are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes such a formula and, if it does, the formula. Undecidable means that the predicate "$\psi$ is satisfiable" on these formulas $\psi$ is not [decidable by a multi-stack machine](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source's claims beyond the statement above. The statement is the case $h \subseteq f \circ g$ of the source's Corollary 2 (p. 235), which speaks of normalized $\forall^{\pi}_{0,2}$-conjunctions extended by two literals of the types listed in its (13). The page reads this as two positive literals of the one type $h \subseteq f \circ g$, as in Theorem 2, which has two positive literals $x \subseteq \mathrm{dom}(f)$ (p. 234); these are the formulas the proof of the corollary produces. It adds the variables $s_0, s_1, \ldots$ and $m_0, m_1, \ldots$ and the coding of formulas, which the source does not fix. It reads $f \circ g$, first $f$ and then $g$, as the page [Domain literals can be replaced by composition literals with identity and inverse maps](domain-literals-via-composition-literals.md) does, after the source's Table 1 (p. 226).

## Depends on

- [Normalized $\forall^{\pi}_{0,2}$-conjunctions](normalized-conjunction.md)
- [Pair-aware interpretations of set and map variables](pair-aware-interpretation.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Domain literals can be replaced by composition literals with identity and inverse maps](domain-literals-via-composition-literals.md)
- [Satisfiability of normalized $\forall^{\pi}_{0,2}$-conjunctions with two domain literals is undecidable](two-domain-literals-satisfiability-undecidable.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- D. Cantone and C. Longo, "A decidable quantified fragment of set theory with ordered pairs and some undecidable extensions", in M. Faella and A. Murano (eds.), *Games, Automata, Logics and Formal Verification (GandALF 2012)*, Electronic Proceedings in Theoretical Computer Science 96, 2012, pp. 224–237, <https://doi.org/10.4204/EPTCS.96.17> (CC BY), read in arXiv:1210.2461v1, the copy EPTCS deposited, with its published page numbers: §5, Corollary 2 and its proof, p. 235; Table 1, p. 226.
