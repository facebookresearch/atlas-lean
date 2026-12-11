# The repeated-reachability reduction for Timer-owned games

This reduction concerns reactive synthesis for **either** player and Church synthesis for **Timer** when Timer owns an ordinary one-clock Büchi condition. The input to the reduction is a four-counter lossy machine, started at its initial location with all counters zero, and a target location $s$. Repeated reachability asks whether some infinite run visits $s$ infinitely often.

In the proposed game Timer spells a run: instructions occur at successive integer times starting at one; multiplicities of counter letters between instructions encode the valuations. For each counter, letters one unit apart match surviving tokens across an instruction. Monitor either continues or immediately declares a structural, timing or counter-update error. Timer's objective rewards a wrong first declaration or, in the absence of a declaration, infinitely many visits to $s$.

The obligation is to verify the one-clock recognition and correctness steps together: when the machine has a run recurrent at $s$, Timer must have a winning controller; when there is no such run, Monitor must have a winning strategy. This requires relating the first local error in the timed word to the legality of the corresponding machine step.

## Depends on

- [Strategies in Timer–Monitor games](timer-monitor-strategies.md)
- [Controllers in Timer–Monitor games](timer-monitor-controllers.md)
- [Lossy counter machines](../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/parameterized-and-infinite-state-verification/lossy-counter-machines/lossy-counter-machines.md)

## Proof depends on

- [Büchi acceptance and looping on a location for lossy counter machines](../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/parameterized-and-infinite-state-verification/lossy-counter-machines/buchi-acceptance-for-lossy-counter-machines-sigma01-complete.md)

## Sources

- S. Lasota, M. Lehaut, J. Parreaux and R. Piórkowski, [“One-Clock Synthesis Problems”](https://doi.org/10.4230/LIPIcs.STACS.2026.64), STACS 2026, §4 (four-counter repeated reachability and lossy steps), §5, Theorem 7, Figure 1 and Lemmas 8–10 (encoding, winning condition and correctness); §5, Theorem 16 and Lemmas 17–22 in [arXiv:2601.04902v1](https://arxiv.org/abs/2601.04902v1).
