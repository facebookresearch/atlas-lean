# Regular resynchronizability of origin transducers is undecidable

Given a pair of two-way nondeterministic transducers $T_1,T_2$ with common finite input and output alphabets,
it is undecidable whether $T_1\preceq T_2$. The question is whether there exists a bounded regular
resynchronizer $R$ such that every origin graph of $T_1$ on a nonempty input can be obtained by redirecting
the origins of some graph of $T_2$ with the same input and output. The same $R$ must work for every graph.

## Remarks

The source's claims beyond the statement above. Kuperberg and Martens also give the
[one-way and restricted-class result](one-way-resynchronizability.md) and
[undecidability of equivalence for one-way transducers](one-way-origin-equivalence.md)
(§5.2, Corollary 25 and Theorem 26, p. 58:12).

They recall that containment for a *fixed* bounded regular resynchronizer is decidable and that the existential
problem is decidable when each transducer has at most one accepting run per input (Theorems 9 and 10, p. 58:7).
For one-way transducers, even under the promise of classical input–output containment, they establish
undecidability of existence of a rational resynchronizer witnessing containment (Corollary 27, p. 58:13).
In that formulation the input and output alphabets are disjoint. The two interleavings of input and output
letters must have identical input projections and identical output projections. A rational resynchronizer
is a regular language of such pairs read in parallel (full version, Appendix A.8, p. 51:20).

## Depends on

- [Origin semantics of transducers and bounded regular resynchronizers](origin-semantics-of-transducers-and-bounded-regu.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Bounded tape use on empty input is undecidable](bounded-tape-undecidable.md)
- [Bounded tape use reduces to regular resynchronizability](bounded-tape-reduction.md)
- [Decidability transfers along mapping reductions](../../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- D. Kuperberg and J. Martens, [*Regular Resynchronizability of Origin Transducers Is Undecidable*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol170-mfcs2020/LIPIcs.MFCS.2020.58/LIPIcs.MFCS.2020.58.pdf), MFCS 2020, LIPIcs 170, article 58, §§2–3, pp. 58:2–58:6, Theorems 9 and 10, p. 58:7, §5, Theorem 20, p. 58:10, and §5.2, proof of Theorem 20 after Theorem 24, Corollary 25, Theorem 26 and Corollary 27, pp. 58:12–58:13.
- D. Kuperberg and J. Martens, [*Regular resynchronizability of origin transducers is undecidable*](https://arxiv.org/pdf/2002.07558v3), full version, arXiv:2002.07558v3 (2020), Appendix A.8, p. 51:20 (rational resynchronizations and Corollary 27).
