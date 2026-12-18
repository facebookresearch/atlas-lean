# Finite word patterns in consecutive digit fibers

Let $\mathbb N=\{0,1,2,\ldots\}$ and let $2\le k<\ell$ be multiplicatively independent integers. Use the digit fibers $S(x)$ for these bases. Let $R,s\in\mathbb N$, and let $r_0,\ldots,r_s$ be a word of length $s+1$ with each $r_j\in\{0,\ldots,R\}$. There exist a positive integer $n$ and natural numbers $m_0<\cdots<m_s$ such that for each integer $0\le i<R$,

$$
S(k^{n+i})\cap[\ell^{m_0},\ell^{m_s}]=\{\ell^{m_j}:0\le j\le s,\ r_j=i\}.
$$

The interval is closed at both ends. The equality prescribes only the rows with $i<R$.

## Depends on

- [Multiplicatively independent bases](../../../../NumberTheory/digits-numeration/numeration-automatic/cobham-s-theorems-on-recognizable-sets/bases-multiplicatively-independent.md)
- [The second nonzero digit relation for powers of two bases](second-nonzero-digit-relation.md)

## Proof depends on

- [An isolated scaled interval near a power of the smaller base](isolated-scaled-power-interval.md)

## Sources

- P. Hieronymi and C. Schulz, "A strong version of Cobham's theorem", Proceedings of STOC 2022 (2022), pp. 1172–1179, doi:10.1145/3519935.3519958; arXiv:2110.11858v2, Lemma 3.4, pp. 9–10, using Lemma 2.2 under its hypothesis $k<\ell$.
