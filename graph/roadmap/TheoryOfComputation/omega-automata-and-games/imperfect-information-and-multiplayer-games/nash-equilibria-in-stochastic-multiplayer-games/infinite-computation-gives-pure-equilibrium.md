# An infinite two-counter computation yields a pure equilibrium of the simulation game won by player 0

**Lemma (Ummels and Wojtczak).** Let $\mathcal M$ be a deterministic [two-counter machine](../../../equivalence-of-models/counter-machines/two-counter-machines-with-zero-test-transitions.md) in which the target state of every zero test has at most one outgoing transition, and let $(\mathcal G_{\mathcal M}, v_0)$ be its [simulation game](two-counter-simulation-game.md). If the computation of $\mathcal M$ is infinite, then $(\mathcal G_{\mathcal M}, v_0)$ has a pure Nash equilibrium under which player $0$ wins with probability $1$.

## Depends on

- [The game simulating a two-counter machine](two-counter-simulation-game.md)
- [Stochastic multiplayer games and the constrained Nash equilibrium problem](stochastic-multiplayer-games-and-the-constrained.md)
- [Two-counter machines with increment, decrement and zero-test transitions](../../../equivalence-of-models/counter-machines/two-counter-machines-with-zero-test-transitions.md)

## Proof depends on

- [Stable safe profiles of the simulation game follow the counter updates](stable-safe-profiles-follow-counter-updates.md): stability of the profile built from the computation.

## Sources

- M. Ummels and D. Wojtczak, *The complexity of Nash equilibria in stochastic multiplayer games*, Logical Methods in Computer Science 7(3), paper 20, 2011, doi:[10.2168/LMCS-7(3:20)2011](https://doi.org/10.2168/LMCS-7(3:20)2011); read as arXiv:1109.4017v2, <https://arxiv.org/abs/1109.4017v2>, which is the published version: Theorem 4.9, the implication from statement (1) to statement (2) in its proof (Section 4.3, p. 30).
