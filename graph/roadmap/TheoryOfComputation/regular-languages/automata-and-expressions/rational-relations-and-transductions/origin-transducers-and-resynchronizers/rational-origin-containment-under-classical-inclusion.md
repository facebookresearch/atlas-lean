# Rational resynchronizability is undecidable even under classical inclusion

Let $T_1,T_2$ be one-way nondeterministic transducers over disjoint finite input and output
alphabets $\Sigma$ and $\Gamma$, with nonempty inputs. Suppose their ordinary input–output
relations, obtained by forgetting origins, satisfy $[\![T_1]\!]\subseteq[\![T_2]\!]$. Even under
this promise, it is undecidable whether some rational resynchronizer $R$ satisfies
$T_1\subseteq R(T_2)$ in origin semantics.

Here a word interleaves input letters with the outputs having each input letter as origin. A
rational resynchronizer relates two such words with the same input projection and the same
output projection; the set of letter-by-letter pairings of related words must be a regular
language over $(\Sigma\cup\Gamma)^2$. In the containment question the old interleaving is from
$T_2$, and every interleaving from $T_1$ must have a match.

The lower and upper transducers of the reduction always satisfy the promised classical
inclusion. In the positive case a left shift gives a rational witness; in the negative case even
a bounded regular witness is impossible. A rational witness on one-way transducers would give a
bounded regular one.

## Depends on

- [Origin semantics of transducers and bounded regular resynchronizers](origin-semantics-of-transducers-and-bounded-regu.md)
- [Regular relations](../regular-and-automatic-relations/regular-relations.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [One-way origin containment is undecidable for classes containing all left shifts](one-way-origin-containment-for-shift-containing-classes.md)
- [Tape boundedness reduces to containment of the lower transducer in the upper](tape-boundedness-reduces-to-origin-containment.md)
- [Rational witnesses lie between left shifts and bounded regular witnesses](rational-witnesses-between-shifts-and-bounded-regular-witnesses.md)

## Sources

- D. Kuperberg and J. Martens, [“Regular Resynchronizability of Origin Transducers Is Undecidable”](https://doi.org/10.4230/LIPIcs.MFCS.2020.58), *MFCS 2020*, LIPIcs 170, article 58. [Full version, arXiv:2002.07558v3](https://arxiv.org/abs/2002.07558v3), §5, Corollary 27 and its preceding paragraph; full version, Appendix A.8 (rational resynchronizers).
