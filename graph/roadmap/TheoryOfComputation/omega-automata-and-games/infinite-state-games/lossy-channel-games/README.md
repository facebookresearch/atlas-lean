# Lossy channel games

Games on lossy channel systems, unbounded FIFO channels that may lose messages, with two players or several concurrent stochastic players; reachability and safety are decidable for two-player games, while weak parity, parity, Büchi and co-Büchi objectives, and verification of the core under almost-sure LTL objectives, are undecidable.

## Concurrent stochastic games

- [Concurrent stochastic lossy channel arena](concurrent-stochastic-lossy-channel-arena.md)
- [Path measure of a strategy profile in a lossy channel arena](strategy-profile-path-measure.md)
- [Almost-sure temporal objectives in lossy channel games](almost-sure-temporal-objective.md)
- [The core of a concurrent stochastic lossy channel game](core-of-a-lossy-channel-game.md)
- [The boundedness reduction for probabilistic lossy channel schedulers](boundedness-reduction-for-schedulers.md)
- [Undecidability of almost-sure recurrence with persistence for lossy channel schedulers](almost-sure-recurrence-and-persistence.md)
- [Undecidability of almost-sure LTL core verification](undecidability-of-almost-sure-ltl-core-verification.md)

There is a decidable fragment. Suppose each player must reach a regular set almost surely or stay in a regular set almost surely. Let $\Gamma=\mathsf{AS}(\varphi)$ be the property to check on the core. Both the existential and the universal question are decidable when $\varphi$ is a conjunction of one of the following three forms, with each $R_j$ a regular set of states:

$$
\bigwedge_j\mathbf F R_j,\qquad \bigwedge_j\mathbf G R_j,\qquad \bigwedge_j\mathbf G\mathbf F R_j.
$$

This is Theorem 32 of D. Stan, M. Najib, A. W. Lin and P. A. Abdulla, [*Concurrent Stochastic Lossy Channel Games*](https://doi.org/10.4230/LIPIcs.CSL.2024.46), CSL 2024, §7.

## Two-player games with nondeterministic losses

- [Weak parity games on lossy channel systems are undecidable](weak-parity-lossy-channel-games-are-undecidable.md)
