# Bounded tape use reduces to regular resynchronizability

There is an algorithm that, given a deterministic machine $M$ for the bounded-tape problem, produces two
one-way nondeterministic transducers $T_{\mathrm{down}},T_{\mathrm{up}}$ over common finite alphabets such that

$$
M\in\mathrm{BoundTape}
\quad\Longleftrightarrow\quad T_{\mathrm{down}}\preceq T_{\mathrm{up}}
\quad\Longleftrightarrow\quad
\exists k\in\mathbb N,\ T_{\mathrm{down}}\subseteq S_k(T_{\mathrm{up}}).
$$

Here $\mathbb N$ includes zero, $S_k$ is the $k$-shift, and $\preceq$ allows any bounded regular resynchronizer.
The pair produced always satisfies classical containment: every input–output pair of $T_{\mathrm{down}}$ is
also an input–output pair of $T_{\mathrm{up}}$ when origins are forgotten.

## Depends on

- [Bounded tape use on empty input](bounded-tape.md)
- [Origin semantics of transducers and bounded regular resynchronizers](origin-semantics-of-transducers-and-bounded-regu.md)
- [Left shifts of origins by a bounded distance](shift-resynchronizer.md)

## Proof depends on

- [Tape use separates bounded shifts from unbounded traversal](domino-traversal-gap.md)
- [A uniform traversal bound characterizes resynchronizability](containment-by-traversal.md)

## Sources

- D. Kuperberg and J. Martens, [*Regular Resynchronizability of Origin Transducers Is Undecidable*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol170-mfcs2020/LIPIcs.MFCS.2020.58/LIPIcs.MFCS.2020.58.pdf), MFCS 2020, LIPIcs 170, article 58, §5.2, paragraph before Example 23, Theorem 24 and its proof, and the observation before Corollary 25, pp. 58:11–58:12.
