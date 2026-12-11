# Simulating a two-way tape on a semi-infinite tape

Given a deterministic single-tape Turing machine whose tape is unbounded in both directions, one can effectively construct a deterministic machine with a single semi-infinite tape that halts on a finite input word if and only if the original machine halts on that word. The original head starts at the first input position, with blanks on both sides of the input.

The simulator stores the two halves of the original tape on two tracks of one tape, reversing the order on the track for the left half. Each tape symbol records a pair of track symbols. The finite control records which track the simulated head is reading; when the simulated head crosses the origin the simulator changes tracks rather than moving past its left endpoint.

## Depends on

- [Halting of a single-tape machine on a two-way tape](../../../computability/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)
- [Halting on a semi-infinite tape](semi-infinite-tape-halting.md)

## Proof depends on

The simulation is given by the transition-table construction in the sources below.

## Sources

- John E. Hopcroft and Jeffrey D. Ullman, *Introduction to Automata Theory, Languages, and Computation*, Addison-Wesley (1979), §7.5, pp. 159–161, proof of Theorem 7.1, two-way to one-way direction (input encoding and simulation of moves on the folded tape).
- Jim Rogers, [*Turing Machines*](https://www.cs.earlham.edu/~jrogers/barn/cs380/handouts/tm.pdf), CS380, Spring 2015, §§3.4–3.5, pp. 12–13 (track alphabet, change of track at the origin, and halting convention).
- Maurice Margenstern, [“The Domino Problem of the Hyperbolic Plane Is Undecidable: New Proof”](https://doi.org/10.25088/ComplexSystems.32.1.19), *Complex Systems* 32(1), 19–56 (2023), §3.3, p. 47 (use of a semi-infinite tape without loss of generality).
