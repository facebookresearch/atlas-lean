# Sum of the exponents and the number of positive roots

Let $R^+$ be a set of positive roots for a finite-dimensional simple complex Lie algebra of rank $r$. There are $r$ exponents counted with multiplicity. If the list is $m_1,\ldots,m_r$, then

$$\sum_{i=1}^r m_i=|R^+|.$$

## Depends on

- [Simple Lie algebra](../../../../Algebra/nonassociative-algebras/simple-lie-algebra.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Exponents of a simple Lie algebra by root height](lie-exponents.md)

## Proof depends on

- [The height counts of the positive roots are non-increasing](height-counts-are-non-increasing.md)
- [Height of a root relative to a base](root-height.md)

## Expansion

A good expansion states, with $r_m$ the number of positive roots of height $m$:

- the positive roots of height one are the simple roots, so $r_1=r$;
- the multiplicities $r_m-r_{m+1}$ are nonnegative and vanish for all large $m$, so the exponents form a finite list;
- the two telescoping sums $\sum_{m\ge1}(r_m-r_{m+1})=r_1$ and $\sum_{m\ge1}m(r_m-r_{m+1})=\sum_{m\ge1}r_m$.

## Sources

The two identities are derived here from the definition of the exponents. The reference is for the height distribution and its dual partition.

- T. Abe, M. Barakat, M. Cuntz, T. Hoge and H. Terao, [*The freeness of ideal subarrangements of Weyl arrangements*](https://arxiv.org/pdf/1304.8033v4), arXiv:1304.8033v4, §1, pp. 1–2 (not read; unverified).
