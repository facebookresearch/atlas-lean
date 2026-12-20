# Equivalence up to bounded regular resynchronization is undecidable

Given two one-way nondeterministic transducers $T_1,T_2$ with common finite input and output alphabets,
it is undecidable whether $T_1\sim T_2$ on nonempty inputs. Here equivalence means both
$T_1\preceq T_2$ and $T_2\preceq T_1$: there must exist bounded regular resynchronizers $R,S$ such that

$$
T_1\subseteq R(T_2)\qquad\text{and}\qquad T_2\subseteq S(T_1).
$$

The two witnesses need not be the same.

## Remarks

The source's claims beyond the statement above. For the transducers of the
[bounded-tape reduction](bounded-tape-reduction.md), Kuperberg and Martens use the pair
$T_{\mathrm{down}}\cup T_{\mathrm{up}}$ and $T_{\mathrm{up}}$, where the union allows an initial choice of either
machine (§5.2, proof of Theorem 26, p. 58:12).

## Depends on

- [Origin semantics of transducers and bounded regular resynchronizers](origin-semantics-of-transducers-and-bounded-regu.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Bounded tape use on empty input is undecidable](bounded-tape-undecidable.md)
- [Bounded tape use reduces to regular resynchronizability](bounded-tape-reduction.md)
- [Decidability transfers along mapping reductions](../../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- D. Kuperberg and J. Martens, [*Regular Resynchronizability of Origin Transducers Is Undecidable*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol170-mfcs2020/LIPIcs.MFCS.2020.58/LIPIcs.MFCS.2020.58.pdf), MFCS 2020, LIPIcs 170, article 58, §4.1, definition after Lemma 11, p. 58:7, and §5.2, Theorem 26 and its proof, p. 58:12.
