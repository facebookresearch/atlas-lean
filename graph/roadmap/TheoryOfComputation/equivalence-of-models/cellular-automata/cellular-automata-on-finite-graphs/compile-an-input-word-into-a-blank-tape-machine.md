# Compiling an input word into an initially blank-tape machine

The fixed-machine halting theorem varies the input word $w$ of a single machine $M$. The blank-tape problem instead fixes the initial tape and varies the machine. The proof needs a reduction between these input conventions.

## Depends on

- [Halting of a single-tape machine](../../../computability/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)

## Proof depends on

None.

## Expansion

For fixed $M$, establish a computable map from $w$ to a finite description of a deterministic, single-head machine $N_w$ with a one-way infinite tape. Prove that $N_w$ reaches its designated halting state on an initially empty tape if and only if $M$ halts on $w$. The construction must account for the input encoding and the one-way tape, not only for the choice of halting state.

## Sources

- Antti Kuusisto and Fabian Reiter, [*Emptiness Problems for Distributed Automata*](https://doi.org/10.4204/EPTCS.256.15), GandALF 2017, EPTCS 256, §5, p. 216, proof of Theorem 5 (the target machine model).
- [The fixed-machine halting theorem](../../../computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md) (the source input convention).
