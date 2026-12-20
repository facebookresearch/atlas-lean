# The bounded-time reduction with four glitch-free stopwatches

The proof obligation is to transform a deterministic two-counter machine into a hierarchical four-stopwatch game and a natural-number deadline $T$. Calls go only to lower components in a fixed order and pass either all four variables by value or all four by reference. Starting with an empty call stack, Achilles must be able to force a target visit within total time $T$ exactly when the machine halts from its first instruction with both counters zero.

## Construction to verify

The first three stopwatches $x,y,z$ encode the instruction count and counters as in the three-clock simulation. The fourth, $u$, can accumulate a proposed delay while $x,y$ are stopped. The tortoise can either let the instruction continue or choose a checking component; a successful challenge branch for Achilles ends at a target, so it need not preserve the scratch values. For increment of the first counter the faithful unchallenged path halves $y$, divides $x$ by $12$, and takes less than $2y$ units of time measured using the entry value of $y$.

Verify the component for each instruction, including the two possible branches of a zero test and the challenges inside that test. Establish one deadline covering the faithful simulated prefix followed by any permitted challenge, and distinguish reaching the halt location on an unchallenged play from reaching a success target on a challenged play.

## Depends on

- [Recursive hybrid automata and their reachability games](recursive-hybrid-automata-and-their-reachability.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Encoding the instruction count and two counters](timed-counter-encoding.md)
- [Checking a halving delay with four glitch-free stopwatches](four-stopwatch-halving-check.md)

## Sources

- S. N. Krishna, L. Manasa and A. Trivedi, [“Improved Undecidability Results for Reachability Games on Recursive Timed Automata”](https://doi.org/10.4204/EPTCS.161.21), *GandALF 2014*, EPTCS 161, Theorem 1(4) and §4.2, Lemma 2 and Figure 4, pp. 252, 257–258.
- The same authors, [“On The Reachability Problem for Recursive Hybrid Automata with One and Two Players”](https://arxiv.org/abs/1406.7289v2), version 2, §5.2, Lemma 7, Figures 10–11 (increment and zero test).
