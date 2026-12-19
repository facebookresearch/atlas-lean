# Constant-time verification is undecidable for multi-tape machines

Given the encoding of a deterministic multi-tape Turing machine $M$, it is undecidable whether there exists a constant $C$ such that $M$ halts within $C$ steps on **every** input. The constant is not part of the input.

## Depends on

- [Turing machines running within a time bound](turing-machines-running-within-a-time-bound.md)

## Proof depends on

- [Polynomial, exponential, and big-O time verification for multi-tape machines](multi-tape-polynomial-exponential-and-big-o-verification.md)

## Sources

- David Gajser, [*Verifying time complexity of Turing machines*](https://doi.org/10.1016/j.tcs.2015.07.028), **Theoretical Computer Science** 600 (2015), 86–97. See [arXiv:1307.3648v2](https://arxiv.org/abs/1307.3648v2), Corollary 3.6.
