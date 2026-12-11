# Tape boundedness reduces to containment of the lower transducer in the upper

There is an effective procedure that takes a finite description of a deterministic Turing
machine $M$ and returns two one-way nondeterministic transducers $T_{\mathrm{down}}$ and
$T_{\mathrm{up}}$ over common finite input and output alphabets. On nonempty inputs, the two
transducers satisfy both of the following properties:

- After forgetting origins, every input–output pair of $T_{\mathrm{down}}$ is also an
  input–output pair of $T_{\mathrm{up}}$, for every $M$.
- A bounded regular resynchronizer can match every origin graph of $T_{\mathrm{down}}$ by
  redirecting the origins of some graph of $T_{\mathrm{up}}$ with the same input and output if
  and only if $M$ visits only boundedly many tape cells during its entire run on empty input.

In the second property the resynchronizer is chosen once for the pair of transducers, not
separately for each input or run. Thus the reduction tests
$T_{\mathrm{down}}\preceq T_{\mathrm{up}}$ even though classical inclusion is guaranteed.

## Depends on

- [Origin semantics of transducers and bounded regular resynchronizers](origin-semantics-of-transducers-and-bounded-regu.md)
- [The machine of a single-tape code](../../../../turing-machines/universal-machines/codes-for-single-tape-turing-machines/machine.md)

## Proof depends on

- [Uniform traversal characterizes containment up to bounded regular resynchronization](uniform-traversal-characterizes-regular-resynchronizability.md)

## Sources

- D. Kuperberg and J. Martens, [“Regular Resynchronizability of Origin Transducers Is Undecidable”](https://doi.org/10.4230/LIPIcs.MFCS.2020.58), *MFCS 2020*, LIPIcs 170, article 58. [Full version, arXiv:2002.07558v3](https://arxiv.org/abs/2002.07558v3), §5.2, Theorem 24 (reduction), the discussion of classical inclusion before Example 23, and its application to Theorem 20.
