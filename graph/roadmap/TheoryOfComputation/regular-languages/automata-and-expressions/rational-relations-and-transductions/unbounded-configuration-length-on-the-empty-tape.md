# Unbounded configuration length on the empty tape is undecidable

Given a deterministic one-tape Turing machine $M$ started on an all-blank tape, no algorithm decides whether, for every $n\in\mathbb N$, its run reaches a configuration of length greater than $n$. The bound is on the size of a configuration, not on the number of computation steps.

Here the tape extends infinitely in both directions. The state set and the alphabet of nonblank symbols are finite and nonempty. The machine starts in its initial state scanning a blank. Each nonhalting step writes a nonblank symbol and moves one cell left or right; an accepting state or an undefined transition halts the machine. A reachable configuration is encoded by the contiguous block of nonblank cells together with the scanned cell if it lies just outside that block. The scanned cell is marked with the current state. The length counts cells in this encoding; the initial configuration has length one.

There are only finitely many configuration words of any bounded length. Thus the lengths are unbounded exactly when the run reaches infinitely many different configurations. If that last property were decidable, so would halting on the empty tape: an infinite set of configurations rules out halting, and in the finite case one can simulate until the machine halts or a configuration repeats. The latter alternative repeats the deterministic future.

## Depends on

- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md) (the fixed-machine, variable-input form; for empty-tape halting, incorporate the input into the machine's initialization)

## Sources

- E. Burjons, F. Frei and M. Raszyk, “From Finite-Valued Nondeterministic Transducers to Deterministic Two-Tape Automata,” [LICS 2021](https://doi.org/10.1109/LICS52264.2021.9470688). [arXiv:2005.13710v3](https://arxiv.org/abs/2005.13710v3), Section VI, Definition 18 and the following configuration encoding, Lemma 19 (infinitely many distinct configurations), and Corollary 20 (arbitrary length).
