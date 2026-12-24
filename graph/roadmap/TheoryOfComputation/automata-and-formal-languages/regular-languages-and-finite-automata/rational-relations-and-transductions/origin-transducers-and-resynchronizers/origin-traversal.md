# Traversal of input positions by old origins

Let $\sigma=(u,v,o)$ and $\sigma'=(u,v,o')$ be origin graphs on the same nonempty input $u$ and the same output $v$.
Write $o$ for the old origin map and $o'$ for the new one. An input position $x$ *traverses* an input position $z$
if some output position $t$ has $o(t)=x$ and satisfies

$$
x\le z<o'(t) \quad\text{or}\quad o'(t)<z\le x.
$$

For an integer $k\ge 0$, the ordered pair $(\sigma,\sigma')$ has *$k$-traversal* if at each $z$ at most $k$ distinct
positions $x$ traverse $z$. Several output letters with the same old origin count only once at $z$.
For empty output the count is zero everywhere.

A resynchronizer has *$k$-traversal* if every pair it relates has $k$-traversal. It has *limited traversal* if
one such $k$ works for all the pairs it relates.

## Depends on

- [Origin semantics of transducers and bounded regular resynchronizers](origin-semantics-of-transducers-and-bounded-regu.md)

## Proof depends on

None.

## Sources

- D. Kuperberg and J. Martens, [*Regular Resynchronizability of Origin Transducers Is Undecidable*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol170-mfcs2020/LIPIcs.MFCS.2020.58/LIPIcs.MFCS.2020.58.pdf), MFCS 2020, LIPIcs 170, article 58, §2.3, p. 58:3, and §4.2, Definition 13 and the definitions following it, p. 58:8.
