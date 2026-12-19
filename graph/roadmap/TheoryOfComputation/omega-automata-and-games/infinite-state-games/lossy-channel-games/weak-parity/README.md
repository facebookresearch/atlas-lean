# Weak parity games on lossy channels

Weak parity looks at the least priority **ever** visited, even if it occurs only once. In a lossy channel game this suffices for undecidability. Two models explain the result: a perfect-information game in which one player controls message loss, and a game in which a partially informed controller proposes action labels while the environment resolves transitions and losses.

## The perfect-information reduction

- [Perfect-information channel games with one-sided losses](one-sided-loss-game.md)
- [Infinite lossy computations from some initial channel contents](infinite-computation.md)
- [The three-rank simulation of an infinite channel computation](three-rank-simulation.md)
- [Weak parity is undecidable when player A can lose messages](perfect-information-undecidability.md)

Abdulla, Bouajjani and d’Orso build an A-LCS game: $A$ chooses the initial words and the simulation moves, while $B$ follows passively. Their §8 gives the A-LCS construction and states the analogous result for B-LCS games, in which only $B$ may lose messages. The remark after Theorem 8.1 identifies Büchi and co-Büchi objectives for the construction.

## The partially informed controller

- [Partially specified lossy channel systems](partially-specified-system.md)
- [Weak steps of a partially specified channel system](weak-step.md)
- [Lossy channel game structures with incomplete information](incomplete-information-game.md)
- [Plays in a lossy channel game under incomplete information](game-play.md)
- [Observation-consistent strategies in a lossy channel game](observation-consistent-strategy.md)
- [Winning a visible weak parity objective](visible-weak-parity.md)
- [Visible weak parity is undecidable under incomplete information](incomplete-information-undecidability.md)

Dimitrova and Finkbeiner use the B-LCS version in Proposition 3: the environment plays the simulating role of $B$, the controller follows passively as $A$, and the priorities do not depend on the channel words. They also state undecidability for ordinary visible parity, which tests the least priority seen *infinitely often*, not the least ever seen. By contrast, their Theorem 1 decides whether an observation-based strategy can keep every play out of a visible error set or force every play to visit a visible goal set. For either of these two objectives it computes a finite-state winning strategy when one exists. Here a visible set is a union of classes of states with the same observation.

## Sources

- P. A. Abdulla, A. Bouajjani and J. d’Orso, [“Monotonic and Downward Closed Games”](https://user.it.uu.se/~parosha/publications/papers/jlc08.pdf), *Journal of Logic and Computation* 18(1) (2008), 153–169, [doi:10.1093/logcom/exm062](https://doi.org/10.1093/logcom/exm062), §§5–6 and §8 (Theorem 8.1 and the following remark).
- R. Dimitrova and B. Finkbeiner, [“Lossy Channel Games under Incomplete Information”](https://eprints.whiterose.ac.uk/id/eprint/156438/7/sr13.pdf), *EPTCS* 112 (2013), 43–51, [doi:10.4204/EPTCS.112.9](https://doi.org/10.4204/EPTCS.112.9), also [arXiv:1303.0790v1](https://arxiv.org/abs/1303.0790v1), Definitions 1–2, Propositions 1–3 and Theorem 1.
