# Simulating a two-way tape on a semi-infinite tape

Given a deterministic single-tape Turing machine whose tape is unbounded in both directions, one can effectively construct a deterministic machine with a single semi-infinite tape that halts on a finite input word if and only if the original machine halts on that word. The original head starts at the first input position, with blanks on both sides of the input.

Before folding the tape, normalize the two-way machine’s partial transition table. Introduce a designated halt state $H$ with no outgoing transitions. For each original state and scanned symbol, keep the original instruction if it is defined; otherwise take one step into $H$ without changing the tape. This step marks precisely the case in which the original run has no next instruction. An infinite run never enters $H$.

The simulator stores the two halves of the original tape on two tracks of one tape, reversing the order on the track for the left half. Each tape symbol records a pair of track symbols. The finite control records which track the simulated head is reading; when the simulated head crosses the origin the simulator changes tracks rather than moving past its left endpoint.

## Depends on

- [Halting of a single-tape machine on a two-way tape](../../../computability/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)
- [Halting on a semi-infinite tape](semi-infinite-tape-halting.md)

## Proof depends on

- [An undefined Post–Turing step enters the simulator’s halting state with the tape unchanged](../../../turing-machines/single-tape/equivalent-tape-representations/step-of-tm0-of-step-eq-none.md)
- [A defined Post–Turing step remains an ordinary simulation step](../../../turing-machines/single-tape/equivalent-tape-representations/step-of-tm0-of-step-eq-some.md)

## Sources

- James Harland, [“Busy beaver machines and the observant otter heuristic (or how to tame dreadful dragons)”](https://www.cs.cmu.edu/~15455/resources/Harland2016.pdf), *Theoretical Computer Science* 646, 61–85 (2016), pp. 66–67 (completing a partial transition table and the extra step for an explicit halt transition).
- [The Post–Turing simulation and its two step lemmas](https://github.com/facebookresearch/atlas-lean/blob/f9e34da2475ade7d9ce7af74a1d17aef8d9713a4/CSLibExt/Computability/Machines/Turing/SingleTape/OfTM0.lean#L231-L319): `ofTM0`, `step_ofTM0_of_step_eq_none`, and `step_ofTM0_of_step_eq_some` give the halt-state normalization on a finite supported set of states over a finite alphabet with a blank and at least one nonblank symbol. These are configuration-step results, not a formalization of the tape fold.
- John E. Hopcroft and Jeffrey D. Ullman, *Introduction to Automata Theory, Languages, and Computation*, Addison-Wesley (1979), §7.5, pp. 159–161, proof of Theorem 7.1, two-way to one-way direction (input encoding and simulation of moves on the folded tape).
- Jim Rogers, [*Turing Machines*](https://www.cs.earlham.edu/~jrogers/barn/cs380/handouts/tm.pdf), CS380, Spring 2015, §§3.4–3.5, pp. 12–13 (track alphabet, change of track at the origin, and halting convention).
- Maurice Margenstern, [“The Domino Problem of the Hyperbolic Plane Is Undecidable: New Proof”](https://doi.org/10.25088/ComplexSystems.32.1.19), *Complex Systems* 32(1), 19–56 (2023), §3.3, p. 47 (use of a semi-infinite tape without loss of generality), and §3.6.2, p. 52 (the simulated halting state).
