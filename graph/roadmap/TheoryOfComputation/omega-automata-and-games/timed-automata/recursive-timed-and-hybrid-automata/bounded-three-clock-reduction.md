# The bounded-time reduction with three unrestricted clocks

For the three-clock lower bound, the proof obligation is to turn each deterministic two-counter machine into a hierarchical timed game with a natural-number deadline $T$. Every clock runs at unit rate, and a call may pass different clocks by different mechanisms. From the specified initial location and valuation with empty call stack, Achilles must be able to force a target visit in total time at most $T$ exactly when the machine halts from its initial instruction with both counters zero.

## Construction to verify

The instruction components are connected according to the machine's jumps. Achilles chooses delays to update the counter encoding. The tortoise may continue or challenge the update; the targets are the halt location and the success locations of the checks. In the increment example the two correct divisions take $\beta+2\alpha/12<2\beta$ along the unchallenged path, where $\alpha=1/(2^{k+c}3^{k+d})$, $\beta=2^{-k}$, and $k$ instructions have already executed with the machine now holding $c,d$. The bounds for successive simulated instructions form a geometric series.

Verify both answers to each zero test, as well as increment and decrement. The time bound must cover not only the simulated prefix, but also a challenge to the last instruction in that prefix. The converse must allow the tortoise to continue forever on a faithful nonhalting simulation or to challenge a wrong choice, so that neither sort of target is forced.

## Depends on

- [Recursive hybrid automata and their reachability games](recursive-hybrid-automata-and-their-reachability.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Encoding the instruction count and two counters](timed-counter-encoding.md)
- [Checking a halving delay with three clocks](three-clock-halving-check.md)

## Sources

- S. N. Krishna, L. Manasa and A. Trivedi, [“Improved Undecidability Results for Reachability Games on Recursive Timed Automata”](https://doi.org/10.4204/EPTCS.161.21), *GandALF 2014*, EPTCS 161, Theorem 1(3) and §4.1, Lemma 1 and Figure 3, pp. 252–256.
- The same authors, [“On The Reachability Problem for Recursive Hybrid Automata with One and Two Players”](https://arxiv.org/abs/1406.7289v2), version 2, §5.1, Lemma 6, Figures 8–9 (increment and zero test).
