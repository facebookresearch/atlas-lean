# Reachability games with at most two glitch-free stopwatches are decidable

Consider a recursive automaton with at most two stopwatches. Each stopwatch has rate $0$ or $1$ at each location. Every box passes either all the stopwatches by value or all by reference. Given the automaton, a partition of its locations between two players, an initial location with empty call stack and specified nonnegative rational stopwatch values, and a set of final locations, there is an algorithm to decide whether the first player can force a visit to a final location. There is no deadline, and the stack need not be empty on reaching the target.

## Proof sketch

The two-stopwatch construction uses finitely many regions of valuations. Its recursive state machine keeps the region at a call as part of the box on the stack. At return, passing all variables by value restores that whole region; passing all by reference uses the current region instead. This gives a finite description of a recursive game, not a finite bound on its stack. Reachability games on recursive state machines are decidable.

## Depends on

- [Recursive hybrid automata and their reachability games](recursive-hybrid-automata-and-their-reachability.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Region reduction for two glitch-free stopwatches](two-stopwatch-region-reduction.md)

## Sources

- S. N. Krishna, L. Manasa and A. Trivedi, [“Improved Undecidability Results for Reachability Games on Recursive Timed Automata”](https://doi.org/10.4204/EPTCS.161.21), *GandALF 2014*, EPTCS 161, §2.2, p. 249 (recursive games), and §3.3, Theorem 2, p. 252.
- The same authors, [“On The Reachability Problem for Recursive Hybrid Automata with One and Two Players”](https://arxiv.org/abs/1406.7289v2), version 2, §§7.1–7.2, Lemmas 14–17 (regions of nonnegative valuations and the recursive game abstraction).
