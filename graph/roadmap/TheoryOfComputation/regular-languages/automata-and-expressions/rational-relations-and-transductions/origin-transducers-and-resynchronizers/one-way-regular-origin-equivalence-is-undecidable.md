# Equivalence up to bounded regular resynchronization is undecidable for one-way transducers

Given two one-way nondeterministic transducers $T_1,T_2$ on nonempty inputs, it is undecidable
whether $T_1\sim T_2$. This means both $T_1\preceq T_2$ and $T_2\preceq T_1$: in each direction
a bounded regular resynchronizer must witness origin containment for all runs. The two witnesses
need not be the same.

For the lower and upper transducers of the tape-boundedness reduction, let
$U=T_{\mathrm{down}}\cup T_{\mathrm{up}}$ be their nondeterministic union. The identity on
origins witnesses $T_{\mathrm{up}}\preceq U$. If the machine uses bounded tape, the left shift
witnessing containment of the lower transducer in the upper also permits every origin to stay
put, so it witnesses $U\preceq T_{\mathrm{up}}$. Conversely, any witness for this last
containment must work on the lower branch of $U$. Thus $U\sim T_{\mathrm{up}}$ exactly in the
tape-bounded case.

## Depends on

- [Origin semantics of transducers and bounded regular resynchronizers](origin-semantics-of-transducers-and-bounded-regu.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Tape boundedness reduces to containment of the lower transducer in the upper](tape-boundedness-reduces-to-origin-containment.md)
- [Tape boundedness on empty input is undecidable](empty-input-tape-boundedness-is-undecidable.md)

## Sources

- D. Kuperberg and J. Martens, [“Regular Resynchronizability of Origin Transducers Is Undecidable”](https://doi.org/10.4230/LIPIcs.MFCS.2020.58), *MFCS 2020*, LIPIcs 170, article 58. [Full version, arXiv:2002.07558v3](https://arxiv.org/abs/2002.07558v3), §5, Theorem 26.
