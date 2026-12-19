# Satisfiability of strategy logic is Σ¹₁-hard

Satisfiability of strategy logic sentences over concurrent game structures is $\Sigma^1_1$-hard, hence not even arithmetical.

**Theorem (Mogavero, Murano, Perelli and Vardi).** The satisfiability problem for [strategy logic](strategy-logic.md), whether a given SL sentence holds at the initial state of some concurrent game structure (with nonempty, at most countable sets of states and actions), is [$\Sigma^1_1$](../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)-hard: every $\Sigma^1_1$ set computably many-one reduces to it, so it is undecidable and lies outside the arithmetical hierarchy. The same holds for its Boolean-goal fragment SL[BG].

[Finite satisfiability of full strategy logic](finite-satisfiability-of-strategy-logic-is-undecidable.md) is a separate problem with a different reduction.

## Depends on

- [Strategy logic](strategy-logic.md)
- [Analytical hierarchy](../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [The arithmetical class $\Sigma_n$](../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

- [The recurrent domino problem is Σ¹₁-complete](recurrent-domino-problem-is-sigma-1-1-complete.md)
- [Recurrent domino systems reduce to satisfiability of strategy logic](recurrent-domino-reduces-to-strategy-logic-satisfiability.md)

## Proof depends on

None.

## Proof sketch

The effective encoding of a recurrent domino instance gives a sentence already in SL[BG] and preserves both yes and no answers. Compose that reduction with the hardness of recurrent domino tiling.

## Sources

- F. Mogavero, A. Murano, G. Perelli and M. Y. Vardi, "Reasoning about strategies: on the satisfiability problem", *Logical Methods in Computer Science* 13(1), Paper 9, 2017, doi:10.23638/LMCS-13(1:9)2017; read as arXiv:1611.08541v3, <https://arxiv.org/abs/1611.08541v3>: Theorem 3.10 in Section 3.2 of arXiv:1611.08541v3, and Theorem 4.2 for SL[BG].
