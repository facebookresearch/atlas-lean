# Containment up to bounded regular resynchronization is undecidable

Theorem 20 of Kuperberg and Martens states the following. Given two two-way nondeterministic
transducers $T_1,T_2$ over common input and output alphabets, it is undecidable whether
$T_1\preceq T_2$. That is, no algorithm decides whether there exists one bounded regular
resynchronizer $R$ such that, on all nonempty inputs, every origin graph of $T_1$ is the result
of applying $R$ to some origin graph of $T_2$ with the same input and output.

The resynchronizer is not given as part of the instance.

## Depends on

- [Origin semantics of transducers and bounded regular resynchronizers](origin-semantics-of-transducers-and-bounded-regu.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [One-way origin containment is undecidable for classes containing all left shifts](one-way-origin-containment-for-shift-containing-classes.md)

## Expansion

To deduce the two-way claim by the source’s one-way reduction, account for the first left move
on an initially blank tape before using unbounded tape to exclude bounded regular witnesses. For
the proof through the restricted one-way result, the positive direction must supply
one left shift that works on every input, not merely some bounded regular witness. This shift
requirement belongs to that proof route; the two-way decision problem itself quantifies over all
bounded regular resynchronizers.

## Sources

- D. Kuperberg and J. Martens, [“Regular Resynchronizability of Origin Transducers Is Undecidable”](https://doi.org/10.4230/LIPIcs.MFCS.2020.58), *MFCS 2020*, LIPIcs 170, article 58. [Full version, arXiv:2002.07558v3](https://arxiv.org/abs/2002.07558v3), §5, Theorem 20 and Corollary 25; §2.2 (simulation of one-way steps).
