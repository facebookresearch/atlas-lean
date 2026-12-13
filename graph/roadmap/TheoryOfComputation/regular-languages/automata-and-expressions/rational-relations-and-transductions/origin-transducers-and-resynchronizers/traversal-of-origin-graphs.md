# Bounded traversal of a pair of origin graphs

Let $\sigma=(u,v,o)$ and $\sigma'=(u,v,o')$ be origin graphs with the same nonempty input word
$u$ and the same output word $v$. For two input positions $x,z$, say that $x$ **traverses** $z$
in the ordered pair $(\sigma,\sigma')$ if some output position $t$ has $o(t)=x$ and satisfies
one of

$$
x\le z<o'(t) \qquad\text{or}\qquad o'(t)<z\le x.
$$

For a nonnegative integer $k$, the pair has **$k$-traversal** if, for every input position $z$,
at most $k$ distinct old origins $x$ traverse $z$. A move counts its starting position but not
its destination. Many output letters moving from the same old origin count only once at any
given $z$; if the output is empty, no position is traversed.

A resynchronizer has $k$-traversal if every pair it relates has $k$-traversal. It has **limited
traversal** if one $k$ works for all those pairs.

## Depends on

- [Origin semantics of transducers and bounded regular resynchronizers](origin-semantics-of-transducers-and-bounded-regu.md)

## Proof depends on

None.

## Sources

- D. Kuperberg and J. Martens, [“Regular Resynchronizability of Origin Transducers Is Undecidable”](https://doi.org/10.4230/LIPIcs.MFCS.2020.58), *MFCS 2020*, LIPIcs 170, article 58. [Full version, arXiv:2002.07558v3](https://arxiv.org/abs/2002.07558v3), §4.2, Definition 13 and the paragraph following it.
