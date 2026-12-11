# One bounded resynchronizer covers every pair with a given traversal bound

Fix finite input and output alphabets and a nonnegative integer $k$. There is a bounded regular
resynchronizer $R$ such that, for **every** pair of origin graphs $(\sigma,\sigma')$ with the
same input and output and with $k$-traversal, $R$ can redirect the origins of $\sigma$ to those
of $\sigma'$. The resynchronizer can depend on $k$, but not on the words or the particular pair.
It need not accept only pairs with $k$-traversal.

The construction uses monadic parameters to mark old origins that send letters to the right and
others to mark those that send letters to the left. The marks can be chosen for each pair. For
each fixed choice of marks, only boundedly many old origins can send letters to any given
destination.

## Depends on

- [Origin semantics of transducers and bounded regular resynchronizers](origin-semantics-of-transducers-and-bounded-regu.md)
- [Bounded traversal of a pair of origin graphs](traversal-of-origin-graphs.md)

## Proof depends on

None.

## Sources

- D. Kuperberg and J. Martens, [“Regular Resynchronizability of Origin Transducers Is Undecidable”](https://doi.org/10.4230/LIPIcs.MFCS.2020.58), *MFCS 2020*, LIPIcs 170, article 58. [Full version, arXiv:2002.07558v3](https://arxiv.org/abs/2002.07558v3), §4.2, Lemmas 14–15 and the proof of Theorem 17; Appendix A.5.
