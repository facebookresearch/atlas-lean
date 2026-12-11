# Top degree grows without bound on copies of a faithful modular representation

Let $G$ be a finite group and $F$ a field of positive characteristic $p$ dividing $|G|$. Suppose the action of $G$ on the finite-dimensional $F$-space $V$ is faithful. For its diagonal action on the $m$-fold direct sum $V^{\oplus m}$,

$$\lim_{m\to\infty} d_G(V^{\oplus m})=+\infty.$$

The group, field and representation are fixed while the number of copies increases.

## Depends on

- [Top degree of the coinvariant algebra](top-degree.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)

## Proof depends on

- [Restricting to a subgroup cannot increase the size of the coinvariants](restricting-the-group.md)
- [Passing to a subrepresentation cannot increase the size of the coinvariants](restricting-the-representation.md)
- [Cauchy's theorem: a finite group whose order is divisible by a prime p has an element of order p](../../../GroupTheory/permutation-groups/symmetric-groups/cauchy-theorem-groups.md)

## Expansion

Restrict to a subgroup of order $p$ and then to the two-dimensional indecomposable submodule used in the proof. The explicit top-degree computation for copies of that cyclic-group module is a further input, not a formula asserted for every faithful representation.

## Related results

- [Faithful action with the prescribed fixed base](https://github.com/facebookresearch/atlas-lean/blob/25e64440bc6ad1f17f677f57724930cac0aeee1c/graph/roadmap/RingTheory/invariant-theory/faithful-actions-and-invariant-fraction-fields/fixed-base-action.md), for comparison: the present hypothesis is injectivity of the representation, not an assertion prescribing a fixed scalar ring.

## Sources

- M. Kohls and M. Sezer, [*On the Top Degree of Coinvariants*](https://arxiv.org/pdf/1211.1876v2), arXiv:1211.1876v2 (12 November 2012), §3, Theorem 8, p. 5 and proof on pp. 5–6. Published in *International Mathematics Research Notices* 2014, 6079–6093.
