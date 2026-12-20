# The unbounded reduction with two unrestricted stopwatches

The proof obligation for the unrestricted two-stopwatch case is to reduce halting from two zero counters to winning a reachability game with no deadline. Construct a hierarchical automaton: its components can be ordered so that every call goes strictly down in the order. Its two variables may each run or stop at a location, and a box may save just one of them by value. The target must be forceable against every opposing strategy exactly when the machine halts.

## Construction to verify

The source starts the machine at $(\ell_0,0,0)$, where $\ell_0$ is its first instruction. In its one-player construction one stopwatch holds $1/(2^c3^d)$ for counters $c,d$, and the other holds zero. Doubling and halving exchange the roles of the stopwatches. For a zero test on $d$, the checking box saves both variables by value and its two exits select the next instruction. Verify that the appropriate exit is reachable for every encoded pair, that an incorrect branch cannot return, and that the instruction components compose to give the halting equivalence. The full version uses one-player reachability as the special case of the game in which the first player makes all choices.

## Depends on

- [Recursive hybrid automata and their reachability games](recursive-hybrid-automata-and-their-reachability.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Sources

- S. N. Krishna, L. Manasa and A. Trivedi, [“Improved Undecidability Results for Reachability Games on Recursive Timed Automata”](https://doi.org/10.4204/EPTCS.161.21), *GandALF 2014*, EPTCS 161, Theorem 1(1), p. 252, and §4, Definition 3.
- The same authors, [“On The Reachability Problem for Recursive Hybrid Automata with One and Two Players”](https://arxiv.org/abs/1406.7289v2), version 2, §4.1, Figure 3, Lemma 1 and Propositions 1–3; §5.3, Lemma 10.
