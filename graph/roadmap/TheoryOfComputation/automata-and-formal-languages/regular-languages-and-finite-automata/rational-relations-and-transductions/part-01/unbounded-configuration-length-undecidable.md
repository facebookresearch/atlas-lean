# Unbounded configuration length on the blank tape is undecidable

Given the finite description of a [deterministic single-tape machine that writes only nonblank symbols](blank-tape-configuration-length.md),
no algorithm decides whether the lengths of the configurations it reaches on the initially blank tape are unbounded.
The bound in question is not supplied as input: the question is whether for every $n\in\mathbb N$ the run
reaches a configuration of length greater than $n$.

## Depends on

- [Configuration length for a machine that writes only nonblank symbols](blank-tape-configuration-length.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../../computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md) (variable-input form; the proof needs the reduction to blank input for the machine model above).

## Remarks

The source's claims beyond the statement above. Burjons, Frei and Raszyk (§VI, Lemma 19 and the paragraph before
Corollary 20) use undecidability of halting with the **machine** given and the tape initially blank. Only finitely
many configuration words fit any fixed length bound. If one could tell whether the run visits infinitely many
distinct configurations, a positive answer would rule out halting. Otherwise one could simulate until the machine
halts or repeats a configuration, the latter entailing a loop.

## Sources

- E. Burjons, F. Frei and M. Raszyk, *From Finite-Valued Nondeterministic Transducers to Deterministic Two-Tape Automata*, LICS 2021, read in [arXiv:2005.13710v3](https://arxiv.org/abs/2005.13710v3), §VI, Definition 18 through Corollary 20.
