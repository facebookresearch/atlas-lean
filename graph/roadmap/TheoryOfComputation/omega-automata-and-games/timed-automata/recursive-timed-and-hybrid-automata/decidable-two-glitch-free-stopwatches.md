# Reachability games with at most two glitch-free stopwatches are decidable

Consider a recursive automaton with at most two stopwatches. Each stopwatch has rate $0$ or $1$ at each location. Every box passes either all the stopwatches by value or all by reference. Given the automaton, a partition of its locations between two players, an initial location with empty call stack and specified nonnegative rational stopwatch values, and a set of final locations, there is an algorithm to decide whether the first player can force a visit to a final location. There is no deadline, and the stack need not be empty on reaching the target.

## Proof obligation

Krishna, Manasa and Trivedi propose recording a region for the two current values and a saved region for each pending call. At return, a call by value restores the saved pair; a call by reference retains the current pair. To use the decision procedure for untimed recursive games, the [region reduction](two-stopwatch-region-reduction.md) must still establish that transitions into call ports and delays in locations with invariants preserve the winner. Finiteness is required of the region description, not of the call stack.

## Depends on

- [Recursive hybrid automata and their reachability games](recursive-hybrid-automata-and-their-reachability.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Region reduction for two glitch-free stopwatches](two-stopwatch-region-reduction.md)

## Sources

- S. N. Krishna, L. Manasa and A. Trivedi, [“Improved Undecidability Results for Reachability Games on Recursive Timed Automata”](https://doi.org/10.4204/EPTCS.161.21), *GandALF 2014*, EPTCS 161, §2.2, p. 249 (recursive games), and §3.3, Theorem 2, p. 252.
- The same authors, [“On The Reachability Problem for Recursive Hybrid Automata with One and Two Players”](https://arxiv.org/abs/1406.7289v2), version 2, §§7.1–7.2, Lemmas 14–17 (regions of nonnegative valuations and the recursive game abstraction).
