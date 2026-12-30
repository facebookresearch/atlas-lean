# Maximal ideals of a localization correspond to the ideals maximal among those disjoint from the inverted set

Let $R$ be a commutative ring with identity, let $S\subseteq R$ be a multiplicative subset, so that $1\in S$ and $st\in S$ whenever $s,t\in S$, and let $\iota:R\to S^{-1}R$ be the canonical map. Let $\Sigma$ be the set of all ideals $\mathfrak b$ of $R$ with $\mathfrak b\cap S=\varnothing$, ordered by inclusion. Then contraction and extension

$$
M\longmapsto\iota^{-1}(M),\qquad P\longmapsto P\,S^{-1}R
$$

are mutually inverse bijections between the set of maximal ideals $M$ of $S^{-1}R$ and the set of maximal elements $P$ of $\Sigma$.

If $0\in S$, both sets are empty. The contraction of a maximal ideal of $S^{-1}R$ is a prime ideal of $R$, but it need not be a maximal ideal of $R$.

## Depends on

- [Localization of a module at a multiplicatively closed subset](../../../../Algebra/modules/module-localization.md), for the module $R$
- [Extension and contraction of ideals along a ring homomorphism](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/extension-and-contraction-of-ideals.md)
- [Maximal ideal of a commutative ring](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal.md)

## Proof depends on

- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](localization-prime-correspondence.md)
- [Ideals maximal among those disjoint from a multiplicative subset are prime](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/ideals-maximal-disjoint-from-multiplicative-set.md), also for the existence of such an ideal above a given one
- [Every maximal ideal of a commutative ring is prime](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal-is-prime.md)
- [Every proper ideal of a commutative ring lies in a maximal ideal](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/proper-ideal-in-maximal-ideal.md)

## Expansion

Source check: find the place in a textbook on commutative algebra, for instance the first book cited below, that states the correspondence for maximal ideals, and compare the statement with it.

## Sources

- David Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in Mathematics 150, Springer-Verlag, 1995: background, for the correspondence of prime ideals.
- J. Chen, *Infinite prime avoidance*, *Beitr. Algebra Geom.* **62** (2021), no. 3, 587–593, DOI `10.1007/s13366-020-00507-6`; in [arXiv:1710.05496v1](https://arxiv.org/abs/1710.05496v1), p. 1, for ideals maximal among those disjoint from the complement of a union of primes: background.
- The statement in this form and its proof are derived here.
