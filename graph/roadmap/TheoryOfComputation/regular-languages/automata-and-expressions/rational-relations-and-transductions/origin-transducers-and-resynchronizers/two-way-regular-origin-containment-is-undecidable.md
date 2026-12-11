# Containment up to bounded regular resynchronization is undecidable

Given two two-way nondeterministic transducers $T_1,T_2$ over common input and output alphabets,
it is undecidable whether $T_1\preceq T_2$. That is, no algorithm decides whether there exists
one bounded regular resynchronizer $R$ such that, on all nonempty inputs, every origin graph of
$T_1$ is the result of applying $R$ to some origin graph of $T_2$ with the same input and
output.

The one-way containment problem already gives this obstruction: a two-way transducer can
simulate the one-way steps while preserving origins. The resynchronizer is not given as part of
the instance.

## Depends on

- [Origin semantics of transducers and bounded regular resynchronizers](origin-semantics-of-transducers-and-bounded-regu.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [One-way origin containment is undecidable for classes containing all left shifts](one-way-origin-containment-for-shift-containing-classes.md)

## Sources

- D. Kuperberg and J. Martens, [“Regular Resynchronizability of Origin Transducers Is Undecidable”](https://doi.org/10.4230/LIPIcs.MFCS.2020.58), *MFCS 2020*, LIPIcs 170, article 58. [Full version, arXiv:2002.07558v3](https://arxiv.org/abs/2002.07558v3), §5, Theorem 20 and Corollary 25; §2.2 (simulation of one-way steps).
