# Finite satisfiability of strategy logic is undecidable

Whether a strategy logic sentence holds in some concurrent game structure with finitely many states and actions is undecidable.

**Theorem (Mogavero, Murano, Perelli and Vardi).** The satisfiability problem on finite models for [strategy logic](strategy-logic.md), whether a given SL sentence holds in some concurrent game structure with finitely many states and actions, is undecidable (Theorem 4.3 of the source).

## Depends on

- [Strategy logic](strategy-logic.md)
- [ATL with strategy contexts](atl-with-strategy-contexts.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

Mogavero et al. use the finite-model undecidability of ATL* with strategy contexts. Troquard and Walther reduce from finite product $S5_n$ ($n\ge 3$), constructing games with finitely many states and moves and recovering a finite product from available moves. A good expansion links that finite-model theorem and the translation preserving satisfiability on finite games. The ATL source allows action availability to vary with state and agent, so the translation should account for the strategy-logic convention of a common action set. Remark 4.4 explicitly excludes using this argument for SL[BG].

## Sources

- F. Mogavero, A. Murano, G. Perelli and M. Y. Vardi, "Reasoning about strategies: on the satisfiability problem", *Logical Methods in Computer Science* 13(1), Paper 9, 2017, doi:10.23638/LMCS-13(1:9)2017; read as arXiv:1611.08541v3, <https://arxiv.org/abs/1611.08541v3>: Theorem 4.3 in Section 4.1 and the paragraph before it; Remark 4.4 for the fragment restriction.
- N. Troquard and D. Walther, "On Satisfiability in ATL with Strategy Contexts", in *Logics in Artificial Intelligence (JELIA 2012)*, pp. 398–410, 2012, [author copy](https://www.inf.unibz.it/~ntroquard/PAPERS/TrWa12jelia.pdf), §4, Theorems 1–2 and Lemma 1, for the finite-product reduction.
