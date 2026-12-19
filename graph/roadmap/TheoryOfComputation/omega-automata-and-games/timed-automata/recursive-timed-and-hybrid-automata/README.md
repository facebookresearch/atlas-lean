# Recursive timed and hybrid automata

Recursive automata can save real-valued variables across a call. In a reachability game the player who owns a location chooses the next move; Achilles tries to force a visit to a target, not necessarily a return with an empty stack. For glitch-free calls, saving all variables or none at each box, the unbounded game is decidable with at most two stopwatches.

- [Recursive hybrid automata and their reachability games](recursive-hybrid-automata-and-their-reachability.md)
- [Reachability games with at most two glitch-free stopwatches are decidable](decidable-two-glitch-free-stopwatches.md)
- [Reachability games on recursive state machines are decidable](decidable-recursive-state-machine-games.md)
- [Region reduction for two glitch-free stopwatches](two-stopwatch-region-reduction.md)

## Undecidability reductions

Theorem 1 of Krishna, Manasa and Trivedi states four undecidability bounds, all even for hierarchical automata. Without a deadline the counts are two unrestricted stopwatches or three glitch-free stopwatches; with a deadline they are three unrestricted clocks or four glitch-free stopwatches. Each reduction starts from the zero-counter initial configuration of a two-counter machine. The time-bounded constructions distinguish a challenge target from the simulated halt instruction.

- [The unbounded reduction with two unrestricted stopwatches](unbounded-two-stopwatch-reduction.md)
- [The unbounded reduction with three glitch-free stopwatches](unbounded-glitch-free-three-stopwatch-reduction.md)
- [The bounded-time reduction with three unrestricted clocks](bounded-three-clock-reduction.md)
- [The bounded-time reduction with four glitch-free stopwatches](bounded-glitch-free-four-stopwatch-reduction.md)

## Encoding and checks

- [Encoding the instruction count and two counters in a timed game](timed-counter-encoding.md)
- [Checking a halving delay with three clocks](three-clock-halving-check.md)
- [Checking a halving delay with four glitch-free stopwatches](four-stopwatch-halving-check.md)

## Sources

- S. N. Krishna, L. Manasa and A. Trivedi, [“Improved Undecidability Results for Reachability Games on Recursive Timed Automata”](https://doi.org/10.4204/EPTCS.161.21), *GandALF 2014*, EPTCS 161, pp. 245–259; [proceedings version](https://arxiv.org/abs/1408.5968v1), Theorems 1–2 and §§4.1–4.2, Lemmas 1–3. Lemma 3 records the bounded-time unrestricted stopwatch corollary of Lemma 1.
- The same authors, [“On The Reachability Problem for Recursive Hybrid Automata with One and Two Players”](https://arxiv.org/abs/1406.7289v2), version 2, §§4.1–4.2, 5 and 7 (full version cited in the proceedings).
