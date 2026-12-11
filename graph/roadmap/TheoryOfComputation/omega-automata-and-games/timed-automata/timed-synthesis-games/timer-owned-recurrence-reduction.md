# The repeated-reachability reduction for Timer-owned games

This reduction concerns reactive synthesis for **either** player and Church synthesis for **Timer** when Timer owns an ordinary one-clock Büchi condition. Its input is a four-counter lossy machine started at its initial location with all counters zero, and a target location $s$. Repeated reachability asks whether some infinite run visits $s$ infinitely often.

In the lossy semantics of §4 used in §5, an instruction leads from its source location to its target with counter valuations $v,v'\in\mathbb N^4$ before and after the step. Write $e_c$ for the unit vector of the instruction's counter $c$, and order valuations componentwise. The allowed steps are:

- **Increment $c$:** $v'\leq v+e_c$.
- **Decrement $c$:** $v(c)>0$ and $v'\leq v-e_c$.
- **Test $c$ for zero:** $v(c)=0$ and $v'\leq v$.

Losses can reduce any component of the result. A zero test checks the **preceding** valuation: a loss during this step cannot enable the test. This differs from the linked loss-before-and-after model, in which a loss may precede the reliable instruction. The source assumes at most one enabled instruction per configuration and that all maximal runs from the initial configuration are infinite; the losses can still give a step several successor valuations.

In the proposed game Timer spells a run: instructions occur at successive integer times starting at one; multiplicities of counter letters between instructions encode the valuations. For each counter, letters one unit apart match surviving tokens across an instruction. Monitor either continues or immediately declares a structural, timing or counter-update error. Timer's objective rewards a wrong first declaration or, in the absence of a declaration, infinitely many visits to $s$.

The obligation is to verify the one-clock recognition and correctness steps together: when the machine has a run recurrent at $s$, Timer must have a winning controller; when there is no such run, Monitor must have a winning strategy. This requires relating the first local error in the timed word to the legality of the corresponding machine step above.

## Depends on

- [Strategies in Timer–Monitor games](timer-monitor-strategies.md)
- [Controllers in Timer–Monitor games](timer-monitor-controllers.md)
- [Lossy counter machines](../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/parameterized-and-infinite-state-verification/lossy-counter-machines/lossy-counter-machines.md) (counter instructions and configurations; the loss convention for this reduction is given above).

## Proof depends on

- [Büchi acceptance and looping on a location for lossy counter machines](../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/parameterized-and-infinite-state-verification/lossy-counter-machines/buchi-acceptance-for-lossy-counter-machines-sigma01-complete.md) (losses before and after instructions there; the reduction uses the four-counter recurrence result under the §4 convention).

## Sources

- S. Lasota, M. Lehaut, J. Parreaux and R. Piórkowski, [“One-Clock Synthesis Problems”](https://doi.org/10.4230/LIPIcs.STACS.2026.64), STACS 2026, §4, pp. 64:8–9 (lossy step relation, assumptions on runs, four-counter repeated reachability); §5, Theorem 7, Figure 1 and Lemmas 8–10 (encoding, winning condition and correctness); §5, Theorem 16 and Lemmas 17–22 in [arXiv:2601.04902v1](https://arxiv.org/abs/2601.04902v1).
