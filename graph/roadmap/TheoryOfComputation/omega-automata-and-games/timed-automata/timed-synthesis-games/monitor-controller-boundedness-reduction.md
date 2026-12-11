# The boundedness reduction for Monitor controllers

This reduction concerns timed Church synthesis when **Timer owns a 1-resetting one-clock reachability condition and Monitor seeks a 1-resetting deterministic timed controller**, with no fixed bound on its number of clocks. An ordinary one-clock Büchi specification without the automatic resets is not the specification in this reduction.

The input is a four-counter lossy machine, started at zero. In the free-test semantics used for its encoding, increments and enabled decrements are exact; a zero-test instruction sets its counter to zero regardless of its previous value. Boundedness asks whether the counter values remain bounded on all runs. Timer lists a pool of fractional parts and plays instructions at rational timestamps; the fractions identify units of each counter. Monitor must decide immediately whether to challenge the current instruction. Timer's reachability condition detects an incorrect response using the prefix of play.

The obligation is to establish the reduction's equivalence: boundedness is to correspond to the existence of a winning Monitor controller. The bounded case uses a finite collection of clocks to store active fractions. In the converse, an unbounded run must rule out **every** finite controller with automatic resets, including controllers that test a clock after it has wrapped around between input letters.

## Depends on

- [Clocks that reset when they reach one](one-resetting-clocks.md)
- [Controllers in Timer–Monitor games](timer-monitor-controllers.md)
- [Lossy counter machines](../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/parameterized-and-infinite-state-verification/lossy-counter-machines/lossy-counter-machines.md)

## Proof depends on

- [Finiteness of reachability sets and unbounded runs of lossy counter machines](../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/parameterized-and-infinite-state-verification/lossy-counter-machines/finiteness-for-lossy-counter-machines-sigma01-complete.md)
- [Tracking bounded counter encodings with resetting clocks](bounded-counter-tracking.md)

## Sources

- S. Lasota, M. Lehaut, J. Parreaux and R. Piórkowski, [“One-Clock Synthesis Problems”](https://doi.org/10.4230/LIPIcs.STACS.2026.64), STACS 2026, §4 and §6, Theorem 11, Claim 12, Lemmas 13–14, Theorem 15 and Lemma 16 (boundedness reduction, one-clock specification, prefix properties and controller); §6, Theorems 23 and 27 in [arXiv:2601.04902v1](https://arxiv.org/abs/2601.04902v1).
