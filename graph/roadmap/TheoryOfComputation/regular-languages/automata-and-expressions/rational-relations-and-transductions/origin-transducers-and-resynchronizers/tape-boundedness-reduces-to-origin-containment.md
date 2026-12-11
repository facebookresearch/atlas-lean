# Tape boundedness reduces to containment of the lower transducer in the upper

The reduction asserted in Theorem 24 of Kuperberg and Martens is the following: there is an
effective procedure that takes a finite description of a deterministic Turing machine $M$ and
returns two one-way nondeterministic transducers $T_{\mathrm{down}}$ and $T_{\mathrm{up}}$ over
common finite input and output alphabets. On nonempty inputs, the two transducers satisfy both
of the following properties:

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

## Expansion

The missing boundary case is the first transition of a machine that moves left on the initially
blank tape. In the full version, Appendix A.6, after the initial state and separator are
matched, the next unmatched symbols are the state, a blank, and the separator. The left-move
rules expect a tape symbol or a separator **before** the state. Justify how the simulation
continues in this case, including when the machine subsequently moves right without bound. A
proof for machines with a restricted first move must also give an effective reduction to that
restriction that preserves tape boundedness.

A complete construction must preserve classical inclusion on **all** instances. For bounded-tape
machines, the restricted-class corollaries require one parameter-free left shift: some $k$
depending only on the machine such that every required match moves each upper origin $x$ to a
lower origin $y$ with $y\le x\le y+k$. An arbitrary bounded regular witness need not be a shift.
For unbounded-tape machines, prove that no bounded regular witness exists; this includes the
first-left-move case above.

## Sources

- D. Kuperberg and J. Martens, [“Regular Resynchronizability of Origin Transducers Is Undecidable”](https://doi.org/10.4230/LIPIcs.MFCS.2020.58), *MFCS 2020*, LIPIcs 170, article 58. [Full version, arXiv:2002.07558v3](https://arxiv.org/abs/2002.07558v3), §5.2, Theorem 24 (reduction), the discussion of classical inclusion before Example 23, and its application to Theorem 20.
