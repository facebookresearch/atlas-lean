# Infinite two-counter computations reduce to Nash equilibria of simple stochastic multiplayer games

**Lemma (Ummels and Wojtczak).** From every deterministic [two-counter machine](../../../equivalence-of-models/counter-machines/two-counter-machines-with-zero-test-transitions.md) $\mathcal M$ one can compute a finite initialised [simple stochastic multiplayer game](stochastic-multiplayer-games-and-the-constrained.md) $(\mathcal G, v_0)$ with ten players, namely players $0$ and $1$ and players $A^t_j$ and $B^t_j$ for $j \in \{1, 2\}$ and $t \in \{0, 1\}$, such that these three conditions are equivalent:

1. $\mathcal M$ never halts, that is, its computation is infinite;
2. some pure Nash equilibrium of $(\mathcal G, v_0)$ lets player $0$ win almost surely;
3. some Nash equilibrium of $(\mathcal G, v_0)$ lets player $0$ win almost surely.

## Depends on

- [Stochastic multiplayer games and the constrained Nash equilibrium problem](stochastic-multiplayer-games-and-the-constrained.md)
- [Two-counter machines with increment, decrement and zero-test transitions](../../../equivalence-of-models/counter-machines/two-counter-machines-with-zero-test-transitions.md)

## Proof depends on

- [The game simulating a two-counter machine](two-counter-simulation-game.md): the game, for a machine without consecutive zero tests.
- [An infinite two-counter computation yields a pure equilibrium of the simulation game won by player 0](infinite-computation-gives-pure-equilibrium.md): from condition 1 to condition 2.
- [An equilibrium of the simulation game won by player 0 yields an infinite two-counter computation](equilibrium-won-by-player-0-gives-infinite-computation.md): from condition 3 to condition 1.

## Expansion

This page becomes ready once:

- Every deterministic two-counter machine can be transformed, computably, into a deterministic two-counter machine in which the target state of every zero test has at most one outgoing transition and whose computation is infinite exactly when that of the original machine is (proof prerequisite; not yet stated)

## Sources

- M. Ummels and D. Wojtczak, *The complexity of Nash equilibria in stochastic multiplayer games*, Logical Methods in Computer Science 7(3), paper 20, 2011, doi:[10.2168/LMCS-7(3:20)2011](https://doi.org/10.2168/LMCS-7(3:20)2011); read as arXiv:1109.4017v2, <https://arxiv.org/abs/1109.4017v2>, which is the published version: Theorem 4.9 with its proof (pp. 27–31), with Figure 8 (p. 28) and Lemma 4.10 (p. 29).
