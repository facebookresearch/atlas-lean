# Rational witnesses lie between left shifts and bounded regular witnesses

Fix two one-way nondeterministic transducers $T_1,T_2$ over common, disjoint input and output
alphabets and use nonempty inputs. Consider witnesses to origin containment
$T_1\subseteq R(T_2)$. The following implications hold:

- If a left shift by at most some $k\ge 0$ is a witness, then a rational resynchronizer is a
  witness.
- If a rational resynchronizer is a witness, then a bounded regular resynchronizer is a witness.

A $k$-shift permits exactly the origin moves $x\mapsto y$ with $y\le x\le y+k$. A rational
resynchronizer preserves both word projections and is finite-automaton recognizable on paired
input–output interleavings. The first implication uses that the shifts are rational; the second
uses the bounded regular representation of rational resynchronizations on one-way transducers.
It is an implication about existence of a witness, not an assertion that every bounded regular
witness is rational.

## Depends on

- [Origin semantics of transducers and bounded regular resynchronizers](origin-semantics-of-transducers-and-bounded-regu.md)
- [Regular relations](../regular-and-automatic-relations/regular-relations.md)

## Proof depends on

None.

## Sources

- D. Kuperberg and J. Martens, [“Regular Resynchronizability of Origin Transducers Is Undecidable”](https://doi.org/10.4230/LIPIcs.MFCS.2020.58), *MFCS 2020*, LIPIcs 170, article 58. [Full version, arXiv:2002.07558v3](https://arxiv.org/abs/2002.07558v3), §5, paragraph before Corollary 27; Appendix A.8, with the bounded-witness comparison in Appendix A.3, Lemma 38.
