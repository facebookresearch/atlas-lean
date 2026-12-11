# Relating input-word halting to the empty-tape problem

The directed-path reduction starts from a machine description: does that machine, on its initially blank right-infinite tape, reach its designated halting state? The single-tape halting result used for comparison has a different input: it fixes a machine and varies the word on its tape.

To connect the two, specify an effective translation from words for the fixed machine to descriptions of machines of the first kind. Its correctness must relate halting on each word to reaching the designated state on the blank tape, in both directions, respecting the two tape conventions.

## Depends on

- [Halting of a single-tape machine on a word](../../../computability/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)
- [Halting on the empty tape](blank-tape-halting.md)

## Proof depends on

None.

## Sources

- A. Kuusisto and F. Reiter, [“Emptiness Problems for Distributed Automata”](https://doi.org/10.4204/EPTCS.256.15), GandALF 2017, §5, proof of Theorem 5, p. 216 (the source problem of the reduction).
