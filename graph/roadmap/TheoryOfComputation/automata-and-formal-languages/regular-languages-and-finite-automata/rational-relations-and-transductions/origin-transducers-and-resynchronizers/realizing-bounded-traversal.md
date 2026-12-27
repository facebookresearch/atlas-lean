# Realizing all pairs with a given traversal bound

Let $k\ge 0$ be an integer. Suppose the origin graphs $\sigma=(u,v,o)$ and $\sigma'=(u,v,o')$ share a nonempty
input $u$ and an output $v$. If $(\sigma,\sigma')$ has $k$-traversal, then $R_k$ relates $\sigma$ to $\sigma'$:
there is a single valuation of its directional labels for which the move $o(t)\to o'(t)$ is allowed at every
output position $t$. The valuation may depend on the pair of graphs.

## Depends on

- [Origin semantics of transducers and bounded regular resynchronizers](origin-semantics-of-transducers-and-bounded-regu.md)
- [Traversal of input positions by old origins](origin-traversal.md)
- [The traversal resynchronizer](traversal-resynchronizer.md)

## Proof depends on

None.

## Sources

- D. Kuperberg and J. Martens, [*Regular Resynchronizability of Origin Transducers Is Undecidable*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol170-mfcs2020/LIPIcs.MFCS.2020.58/LIPIcs.MFCS.2020.58.pdf), MFCS 2020, LIPIcs 170, article 58, §4.2, Lemma 15 and its proof sketch, pp. 58:8–58:9.
- D. Kuperberg and J. Martens, [*Regular resynchronizability of origin transducers is undecidable*](https://arxiv.org/pdf/2002.07558v3), full version, arXiv:2002.07558v3 (2020), Appendix A.5, proof of Lemma 15, pp. 51:18–51:19 (label reuse at the target).
