# Relating input-word halting to the empty-tape problem

The directed-path reduction varies the machine description and starts the machine on a blank, right-infinite tape. By contrast, the [fixed-machine undecidability theorem](../../../computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md) fixes a single-tape machine and varies the input word.

The task is to give an effective translation from each input word to a machine description. Specify the initial head position and the representation of both sides of the simulated tape on the right-infinite tape, including the left boundary. Prove that the translated machine reaches its designated halting state if and only if the fixed machine halts on that word.

## Depends on

- [Halting of a single-tape machine on a word](../../../computability/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)
- [Specifying the empty-tape machine model](blank-tape-halting.md)

## Proof depends on

None.

## Sources

- A. Kuusisto and F. Reiter, [“Emptiness Problems for Distributed Automata”](https://doi.org/10.4204/EPTCS.256.15), GandALF 2017, §5, proof of Theorem 5, p. 216 (the source problem of the reduction).
