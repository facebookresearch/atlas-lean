# Timed synthesis games

Games in which a timed environment and a controller build a timed word against a winning condition given by a timed automaton, and the undecidability of synthesizing winning strategies or timed controllers.

## One-clock synthesis

Timer supplies the letters and delays; Monitor answers each timed move with a letter. **Owner** is the player who wins on acceptance, not necessarily the **Agent** whose strategy or controller is sought. There are four choices of Owner and Agent, and two questions for each choice: does Agent have a winning strategy (reactive synthesis), or a winning controller (Church synthesis)?

- [One-clock automata on rational timed words](rational-one-clock-specifications.md)
- [Strategies in Timer–Monitor games](timer-monitor-strategies.md)
- [Controllers in Timer–Monitor games](timer-monitor-controllers.md)

### When Monitor owns the condition

For an ordinary one-clock Büchi condition, Lasota, Lehaut, Parreaux and Piórkowski use universality for reactive synthesis with either Agent and for Church synthesis with Monitor as Agent. Timer as controller calls for a different source problem: universality on every sampling grid, not universality on all rational words without a fixed grid.

- [Universality with nondecreasing rational timestamps](rational-universality-bridge.md)
- [Monitor-owned reactive synthesis with one clock is undecidable](monitor-owned-reactive-synthesis.md)
- [Synthesizing Monitor's controller for its own one-clock condition is undecidable](monitor-owned-monitor-controller.md)
- [Bounded recurrent computations with channel insertion errors](bounded-channel-recurrence.md)
- [Universal sampled universality for one-clock Büchi automata](sampled-universality.md)
- [A winning Timer controller supplies a sampled counterexample](timer-controller-grid-witness.md)
- [The sampled-word reduction for Timer controllers](timer-controller-sampled-reduction.md)

### When Timer owns the condition

The repeated-reachability construction concerns reactive synthesis for either Agent and Church synthesis for Timer, with an ordinary one-clock Büchi condition. The boundedness construction concerns Church synthesis for Monitor. Here the paper allows automatic resets at one in **both** the one-clock reachability specification and Monitor's controller. It does not give an undecidability theorem for this last case with both machines ordinary.

- [The repeated-reachability reduction for Timer-owned games](timer-owned-recurrence-reduction.md)
- [Clocks that reset when they reach one](one-resetting-clocks.md)
- [Tracking bounded counter encodings with resetting clocks](bounded-counter-tracking.md)
- [The boundedness reduction for Monitor controllers](monitor-controller-boundedness-reduction.md)

In [“One-Clock Synthesis Problems”](https://doi.org/10.4230/LIPIcs.STACS.2026.64), STACS 2026, Table 2 and Theorems 4, 6, 7 and 11 give the authors' undecidability classification for these eight questions. These are Theorems 13, 15, 16 and 23, respectively, in [arXiv:2601.04902v1](https://arxiv.org/abs/2601.04902v1). The authors also announce analogous results for one-register automata over data words; those are not the timed statements above (abstract and §1, p. 64:3).

## Other synthesis games

- [Timed synthesis with an unbounded number of controller clocks is undecidable](timed-synthesis-with-unbounded-clocks.md)
- [Timed games under delayed control are undecidable](timed-games-under-delayed-control-are-undecidable.md)
