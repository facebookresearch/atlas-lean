# Division closure for a projective Cartesian set

Let $K=\mathbb F_q$, where $q$ is a prime power, and choose subsets $A_0,\ldots,A_n$ of $K$ with $2\le |A_0|\le\cdots\le |A_n|$. Let $\mathcal X\subseteq\mathbb P^n(K)$ consist of the points with **at least one** nonzero representative $(a_0,\ldots,a_n)$ in $A_0\times\cdots\times A_n$. Here “nonzero” means the coordinates are not all zero.

The authors call this a **projective nested Cartesian set** when both of the following hold:

- $0\in A_i$ for every $0\le i\le n$.
- For every $0\le i<j\le n$, if $a\in A_i\setminus\{0\}$ and $b\in A_j$, then $b/a\in A_j$.

Thus it is division by the earlier coordinate that preserves the later coordinate set; the definition does not require $A_i\subseteq A_j$.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md), for division by nonzero elements.
- [The Galois field with pⁿ elements](../../../../FieldTheory/finite-fields/finite-field-existence.md), for the finite coefficient field.
- [Projective space](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/proj-space.md), for the equivalence of nonzero coordinate vectors up to a common nonzero scalar.
- [Cartesian product of two sets in Zermelo–Fraenkel set theory](../../../../SetTheory/axiomatic-set-theory/cartesian-product.md), iterated to form tuples with one entry from each coordinate set.
- [Cardinality of a finite set](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md), for the ordering of the sizes of the coordinate sets.

## Proof depends on

None.

## Expansion

Specify membership by the existence of a representative in the Cartesian product. A rescaling gives the same projective point, but the rescaled coordinates need not lie in the prescribed sets.

## Sources

- C. Carvalho, V. G. Lopez Neumann and H. H. López, [*Projective nested cartesian codes*](https://doi.org/10.1007/s00574-016-0010-z), *Bulletin of the Brazilian Mathematical Society, New Series* **48** (2017), no. 2, 283–302. Locators for [arXiv:1411.6819v2](https://arxiv.org/pdf/1411.6819v2): the point set and cardinality convention are on p. 1; the quotient notation and Definition 2.1 are on p. 5.
