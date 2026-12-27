# Bounded tape use on empty input is undecidable

There is no algorithm that takes the finite description of a deterministic single-tape Turing machine $M$
and always decides whether $M\in\mathrm{BoundTape}$. The input to the machine being tested is empty;
the bound on the number of cells it visits may depend on $M$.

## Depends on

- [Bounded tape use on empty input](bounded-tape.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../../computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [Decidability transfers along mapping reductions](../../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- D. Kuperberg and J. Martens, [*Regular Resynchronizability of Origin Transducers Is Undecidable*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol170-mfcs2020/LIPIcs.MFCS.2020.58/LIPIcs.MFCS.2020.58.pdf), MFCS 2020, LIPIcs 170, article 58, §5, paragraph introducing BoundTape after Theorem 20, p. 58:10 (statement and reduction source).
- D. Kuperberg and J. Martens, [*Regular resynchronizability of origin transducers is undecidable*](https://arxiv.org/pdf/2002.07558v3), full version, arXiv:2002.07558v3 (2020), Appendix A.7, Lemma 39 and its proof, p. 51:19.
