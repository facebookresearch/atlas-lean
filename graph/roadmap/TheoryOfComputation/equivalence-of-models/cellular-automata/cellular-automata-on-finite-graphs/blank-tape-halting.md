# Halting on an initially empty tape

There is no algorithm which, given a deterministic Turing machine with one head on a single tape that is infinite to the right and initially empty, decides whether the machine eventually reaches its designated halting state. The machine is the input; the initial tape is fixed.

## Depends on

- [Halting of a single-tape machine](../../../computability/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Compiling an input word into an initially blank-tape machine](compile-an-input-word-into-a-blank-tape-machine.md)
- [The halting problem for single-tape machines is undecidable](../../../computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)

## Sources

- Antti Kuusisto and Fabian Reiter, [*Emptiness Problems for Distributed Automata*](https://doi.org/10.4204/EPTCS.256.15), GandALF 2017, EPTCS 256, §5, p. 216, proof of Theorem 5 (the halting problem used as the source of the reduction).
