# Truncated sums of exponents from positive-root layers

Let $R^+$ be a set of positive roots for a finite-dimensional simple complex Lie algebra of rank $r$. Let $r_j$ count the positive roots of height $j$, and list the exponents defined by this height distribution as $m_1,\ldots,m_s$, repeating each according to its multiplicity.

For every integer $h\ge 1$,

$$
\sum_{i=1}^s \min(m_i,h)
= \sum_{j=1}^h r_j
= \#\{\alpha\in R^+ : \operatorname{ht}(\alpha)\le h\}.
$$

At $h=1$ the sum is the rank $r$. For $h$ at least the largest positive-root height, the sum is untruncated and

$$
\sum_{i=1}^s m_i = |R^+|.
$$

## Depends on

- [Simple Lie algebra](../../../../Algebra/nonassociative-algebras/simple-lie-algebra.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Height of a root relative to a base](root-height.md)
- [Exponents of a simple Lie algebra by root height](lie-exponents.md)

## Proof depends on

- [Root-height counts as the tails of the Lie exponent multiset](root-height-counts-as-the-tails-of-the-lie-exponent-multiset.md)

## Sources

The truncated and full sums are derived here. The reference is for the height distribution and its dual partition.

- T. Abe, M. Barakat, M. Cuntz, T. Hoge and H. Terao, [*The freeness of ideal subarrangements of Weyl arrangements*](https://arxiv.org/pdf/1304.8033v4), arXiv:1304.8033v4, §1, pp. 1–2 (not read; unverified).
