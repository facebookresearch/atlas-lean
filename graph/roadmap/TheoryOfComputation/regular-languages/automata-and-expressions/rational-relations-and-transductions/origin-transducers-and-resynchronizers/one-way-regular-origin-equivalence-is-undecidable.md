# Equivalence up to bounded regular resynchronization is undecidable for one-way transducers

Theorem 26 of Kuperberg and Martens states the following. Given two one-way nondeterministic
transducers $T_1,T_2$ on nonempty inputs, it is undecidable whether $T_1\sim T_2$. This means
both $T_1\preceq T_2$ and $T_2\preceq T_1$: in each direction a bounded regular resynchronizer
must witness origin containment for all runs. The two witnesses need not be the same.

## Depends on

- [Origin semantics of transducers and bounded regular resynchronizers](origin-semantics-of-transducers-and-bounded-regu.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Tape boundedness reduces to containment of the lower transducer in the upper](tape-boundedness-reduces-to-origin-containment.md)
- [Tape boundedness on empty input is undecidable](empty-input-tape-boundedness-is-undecidable.md)

## Expansion

The source replaces the lower transducer by its nondeterministic union with the upper one. First
justify the containment reduction when the machine’s first move on a blank tape is left. Then
check both directions for the union. In the positive case a single left shift that works for the
lower branch can also leave every origin of the upper branch fixed, but the existence of such a
shift needs proof. In the negative case the union still includes the lower branch whose
containment must be ruled out.

## Sources

- D. Kuperberg and J. Martens, [“Regular Resynchronizability of Origin Transducers Is Undecidable”](https://doi.org/10.4230/LIPIcs.MFCS.2020.58), *MFCS 2020*, LIPIcs 170, article 58. [Full version, arXiv:2002.07558v3](https://arxiv.org/abs/2002.07558v3), §5, Theorem 26.
