# The all-shared vector-game reduction from counter-machine halting

The vector-game part of Bérard, Bollig, Lehaut and Sznajder’s Theorem 17 starts from a two-counter machine with finite state set $Q$, transitions $\Delta$, both counters initially zero, and a designated halting state. Its target asks whether System wins a parameterized vector game with **some** number of shared tokens and no private tokens.

The proposed game uses bound four, system letters for states and transitions together with two fresh letters $a_1,a_2$, and one fresh environment letter $b$. In the intended representation, the value of counter $i$ is the number of tokens at the location with two $a_i$’s, two $b$’s and zero in the other coordinates. An increment brings a fresh token to this location; a decrement moves a token on to four $a_i$’s and four $b$’s. Environment acknowledges the intermediate moves.

The proof task is to verify a reduction in both directions: a run from the initial configuration to the halting state must yield a win for a sufficiently large finite population, and every winning strategy for any allowed population must yield a halting run from the initial configuration. The latter direction concerns **all** legal System moves, not just moves in a simulated run.

## Depends on

- [Parameterized vector games on bounded action counts](parameterized-vector-games.md)
- [Halting instances in the two-counter reductions](two-counter-halting-instances.md)

## Proof depends on

- [Undecidability of two-counter halting](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Sources

- B. Bérard, B. Bollig, M. Lehaut and N. Sznajder, [Parameterized Synthesis for Fragments of First-Order Logic over Data Words](https://doi.org/10.1007/978-3-030-45231-5_6), FoSSaCS 2020, §5, proof of Theorem 17 and Table 2; [full version](https://arxiv.org/abs/1910.14294v1), Appendix E, simulation of a halting run and extraction of a run from a winning strategy.
