# Finite-state Nash equilibria with constrained payoff are undecidable

Whether a stochastic multiplayer game has a finite-state Nash equilibrium with constrained payoff is undecidable, even for
simple stochastic multiplayer games with fourteen players, both for randomized and for pure finite-state profiles.

Let FinNE and PureFinNE be the decision problems of
[stochastic multiplayer games and the constrained Nash equilibrium problem](stochastic-multiplayer-games-and-the-constrained.md): given a
finite initialised game $(\mathcal{G}, v_0)$ and rational thresholds $\vec{x}, \vec{y}$, is there a finite-state (for
PureFinNE, a pure finite-state) Nash equilibrium with payoff between $\vec{x}$ and $\vec{y}$? The equilibrium condition still
ranges over all deviations, finite-state or not.

**Theorem.** FinNE and PureFinNE are undecidable, even when restricted to simple stochastic multiplayer games with $14$
players.

The number of players is fixed; everything else is part of the input. For PureFinNE the source lowers the bound to $13$
players. PureFinNE is recursively enumerable, since pure finite-state profiles can be enumerated and each can be checked on a
finite Markov chain and finitely many finite Markov decision processes; the plain problem NE is
[not recursively enumerable](constrained-nash-equilibria-in-ssmgs-not-re.md).

## Depends on

- [Stochastic multiplayer games and the constrained Nash equilibrium problem](stochastic-multiplayer-games-and-the-constrained.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Infinite two-counter computations reduce to Nash equilibria of simple stochastic multiplayer games](two-counter-reduction-to-nash-equilibria.md)
- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Halting is undecidable](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Two-counter halting reduces to qualitative FinNE and PureFinNE](two-counter-halting-to-finite-state-equilibria.md)
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- M. Ummels and D. Wojtczak, "The complexity of Nash equilibria in stochastic multiplayer games", *Logical Methods in Computer Science* 7(3), paper 20, 2011, doi:10.2168/LMCS-7(3:20)2011; Theorem 4.14 of the version arXiv:1109.4017v2 with its proof sketch, Remark 4.15 (thirteen players for PureFinNE), and the discussion before Theorem 4.14 (PureFinNE is recursively enumerable).
