# An equilibrium of the simulation game won by player 0 yields an infinite two-counter computation

**Lemma (Ummels and Wojtczak).** Let $\mathcal M$ be a deterministic [two-counter machine](../../../equivalence-of-models/counter-machines/two-counter-machines-with-zero-test-transitions.md) in which the target state of every zero test has at most one outgoing transition, and let $(\mathcal G_{\mathcal M}, v_0)$ be its [simulation game](two-counter-simulation-game.md). If some Nash equilibrium of $(\mathcal G_{\mathcal M}, v_0)$ lets player $0$ win with probability $1$, then the computation of $\mathcal M$ is infinite.

## Depends on

- [The game simulating a two-counter machine](two-counter-simulation-game.md)
- [Stochastic multiplayer games and the constrained Nash equilibrium problem](stochastic-multiplayer-games-and-the-constrained.md)
- [Two-counter machines with increment, decrement and zero-test transitions](../../../equivalence-of-models/counter-machines/two-counter-machines-with-zero-test-transitions.md)

## Proof depends on

- [Stable safe profiles of the simulation game follow the counter updates](stable-safe-profiles-follow-counter-updates.md): the counter values read off an equilibrium.

## Sources

- M. Ummels and D. Wojtczak, *The complexity of Nash equilibria in stochastic multiplayer games*, Logical Methods in Computer Science 7(3), paper 20, 2011, doi:[10.2168/LMCS-7(3:20)2011](https://doi.org/10.2168/LMCS-7(3:20)2011); read as arXiv:1109.4017v2, <https://arxiv.org/abs/1109.4017v2>, which is the published version: Theorem 4.9, the implication from statement (3) to statement (1) in its proof (Section 4.3, pp. 30–31).
