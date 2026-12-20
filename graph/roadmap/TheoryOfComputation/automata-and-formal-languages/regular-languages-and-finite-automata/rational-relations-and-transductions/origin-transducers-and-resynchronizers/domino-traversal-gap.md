# Tape use separates bounded shifts from unbounded traversal

From a deterministic machine $M$ as in the bounded-tape problem one can effectively construct a finite family
of dominoes over $\Gamma=A\uplus Q\uplus\{\#\}$, where $A$ is the tape alphabet, $Q$ the state set and $\#$ a
fresh separator. Use the initial state $q_0$ of $M$ and these dominoes to form $T_{\mathrm{down}}$ and
$T_{\mathrm{up}}$. The same construction has all the following properties:

- Every input–output pair of $T_{\mathrm{down}}$ is an input–output pair of $T_{\mathrm{up}}$, ignoring origins.
- If $M\in\mathrm{BoundTape}$, then for some integer $k\ge 0$ one has
  $T_{\mathrm{down}}\subseteq S_k(T_{\mathrm{up}})$, where $S_k$ is the $k$-shift.
- If $M\notin\mathrm{BoundTape}$, then for every integer $k\ge 0$ there is an origin graph $\sigma'$ of
  $T_{\mathrm{down}}$ such that for every origin graph $\sigma$ of $T_{\mathrm{up}}$ with the same input and
  output, some input position is traversed by more than $k$ distinct old origins in $(\sigma,\sigma')$.

## Depends on

- [Bounded tape use on empty input](bounded-tape.md)
- [One-way origin transducers from dominoes](domino-transducers.md)
- [Origin semantics of transducers and bounded regular resynchronizers](origin-semantics-of-transducers-and-bounded-regu.md)
- [Left shifts of origins by a bounded distance](shift-resynchronizer.md)
- [Traversal of input positions by old origins](origin-traversal.md)

## Proof depends on

None.

## Sources

- D. Kuperberg and J. Martens, [*Regular Resynchronizability of Origin Transducers Is Undecidable*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol170-mfcs2020/LIPIcs.MFCS.2020.58/LIPIcs.MFCS.2020.58.pdf), MFCS 2020, LIPIcs 170, article 58, §5.1, Lemma 21 and Example 22, pp. 58:10–58:11, §5.2, discussion before Example 23 and the two cases in the proof of Theorem 24, pp. 58:11–58:12.
- D. Kuperberg and J. Martens, [*Regular resynchronizability of origin transducers is undecidable*](https://arxiv.org/pdf/2002.07558v3), full version, arXiv:2002.07558v3 (2020), Appendix A.6, p. 51:19 (domino construction).
