# Recurrent domino systems reduce to satisfiability of strategy logic

From a recurrent domino system one can build a strategy logic sentence that is satisfiable exactly when the system has a solution.

**Lemma (Mogavero, Murano, Perelli and Vardi).** For every [recurrent domino system](recurrent-domino-problem-is-sigma-1-1-complete.md) $\mathcal D$ one can effectively construct a sentence $\varphi^{\mathit{dom}} = \varphi^{\mathit{grd}} \wedge \varphi^{\mathit{til}} \wedge \varphi^{\mathit{rec}}$ of [strategy logic](strategy-logic.md), in its Boolean-goal fragment SL[BG], that is satisfiable if and only if $\mathcal D$ has a solution.

## Depends on

- [Strategy logic](strategy-logic.md)
- [The recurrent domino problem is Σ¹₁-complete](recurrent-domino-problem-is-sigma-1-1-complete.md)

## Proof depends on

None.

## Proof sketch

The grid conjunct defines one strategy order for each of two agents. The proof uses the natural-number chains of equivalence classes as coordinates; joint choices of strategies determine the tile at their intersection. The tiling conjunct assigns one tile per position and enforces the horizontal and vertical matching relations between consecutive classes. The recurrence conjunct uses the least row and requires another occurrence further to the right after each witnessed occurrence. Thus a model yields a recurrent tiling. Conversely a tiling supplies a model whose initial joint action picks its two coordinates, using actions indexed by $\mathbb N$ and $2|D|+1$ states. A finite state set here does not make this a finite model, because its action set is infinite.

## Sources

- F. Mogavero, A. Murano, G. Perelli and M. Y. Vardi, "Reasoning about strategies: on the satisfiability problem", *Logical Methods in Computer Science* 13(1), Paper 9, 2017, doi:10.23638/LMCS-13(1:9)2017; read as arXiv:1611.08541v3, <https://arxiv.org/abs/1611.08541v3>: Section 3 (the sentences $\varphi^{ord}$, $\varphi^{grd}$, $\varphi^{til}$, $\varphi^{rec}$, Lemmas 3.2 and 3.7 to 3.9, Theorem 3.10 and its proof) and the remark before Theorem 4.2 that $\varphi^{dom}$ lies in SL[BG].
