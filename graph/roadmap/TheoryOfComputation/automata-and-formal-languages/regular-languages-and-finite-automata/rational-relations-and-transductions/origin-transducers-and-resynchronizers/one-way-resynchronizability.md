# Undecidability for one-way transducers and classes containing all shifts

Fix a class $\mathcal C$ of bounded regular resynchronizers that includes the $k$-shift $S_k$ for every integer
$k\ge 0$ over each input alphabet. No algorithm decides, given two one-way nondeterministic transducers
$T_1,T_2$ with common finite input and output alphabets, whether

$$
\exists R\in\mathcal C,\qquad T_1\subseteq R(T_2).
$$

The transducers operate on nonempty inputs. The resynchronizer must work for all origin graphs of $T_1$;
it is not part of the input. This includes the case of the entire class of bounded regular resynchronizers,
where the question is whether $T_1\preceq T_2$.

## Remarks

The source's claims beyond the statement above. Kuperberg and Martens identify containment up to the
unbounded universal resynchronizer with classical containment (§3.4, p. 58:6). The pairs in their
[bounded-tape reduction](bounded-tape-reduction.md) always satisfy classical containment (§5.2, p. 58:11).

## Depends on

- [Origin semantics of transducers and bounded regular resynchronizers](origin-semantics-of-transducers-and-bounded-regu.md)
- [Left shifts of origins by a bounded distance](shift-resynchronizer.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Bounded tape use on empty input is undecidable](bounded-tape-undecidable.md)
- [Bounded tape use reduces to regular resynchronizability](bounded-tape-reduction.md)
- [Decidability transfers along mapping reductions](../../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- D. Kuperberg and J. Martens, [*Regular Resynchronizability of Origin Transducers Is Undecidable*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol170-mfcs2020/LIPIcs.MFCS.2020.58/LIPIcs.MFCS.2020.58.pdf), MFCS 2020, LIPIcs 170, article 58, §3.4, p. 58:6, opening of §4, p. 58:7, §5, p. 58:10, and §5.2, pp. 58:11–58:12, especially Corollary 25.
