# Localization criteria for prime avoidance by a family of prime ideals

Let $R$ be a commutative ring with $1\ne 0$. Fix a subset $\Lambda$ of $\operatorname{Spec}(R)$, with no finiteness assumption. Put

$$
U=\bigcup_{\mathfrak p\in\Lambda}\mathfrak p,\qquad W=R\setminus U,\qquad A=W^{-1}R.
$$

The union is a union of subsets, not a sum of ideals. Since each $\mathfrak p\in\Lambda$ is prime, $W$ is multiplicatively closed. Let $c(Q)=\iota^{-1}(Q)$ denote contraction along the canonical map $\iota:R\to A$. Write $\Lambda_{\max}$ for the members of $\Lambda$ that are maximal **within $\Lambda$** under inclusion, and set

$$
\downarrow\!\Lambda=\{\mathfrak q\in\operatorname{Spec}(R):\mathfrak q\subseteq\mathfrak p\text{ for some }\mathfrak p\in\Lambda\}.
$$

This is an order-theoretic downward closure, not a Zariski closure.

**Theorem (Chen, Theorem 4, conditions (1), (3) and (5)).** The following are equivalent:

1. The family $\Lambda$ satisfies prime avoidance: whenever an ideal $I$ of $R$ is contained in $U$, it is contained in at least one member of $\Lambda$.
2. $\{c(M):M\text{ is a maximal ideal of }A\}=\Lambda_{\max}$.
3. $\{c(Q):Q\in\operatorname{Spec}(A)\}=\downarrow\!\Lambda$.

Both equalities compare sets of prime ideals in $R$. In the second condition it is $M$ that is maximal in $A$; its contraction need not be maximal in $R$.

## Depends on

- The base is a nonzero [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md). Condition 1 quantifies over every [Ideal of a ring](../../../../commutative-rings/ideals-and-ideal-operations/ideal.md); the members of $\Lambda$ satisfy [Prime ideal of a commutative ring](../../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md).
- $A$ is the case $M=R$ of [Localization of a module at a multiplicatively closed subset](../../../../../Algebra/modules/module-localization.md).
- Use [Extension and contraction of ideals along a ring homomorphism](../../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/extension-and-contraction-of-ideals.md) for $c$. The term [Maximal ideal of a commutative ring](../../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal.md) in condition 2 applies in $A$.
- [Prime avoidance](../../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-avoidance.md) gives the classical finite-family result; Chen’s criterion tests a given family even when that result does not apply.

## Proof depends on

- [Ideals maximal among those disjoint from a multiplicative subset are prime](../../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/ideals-maximal-disjoint-from-multiplicative-set.md) supplies a maximal $W$-disjoint prime above any ideal missing $W$; under avoidance each such maximal prime lies in $\Lambda$ and these primes are exactly $\Lambda_{\max}$ (v1, pp. 1, 4).
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../localization-of-ideals-and-submodules/localization-prime-correspondence.md) identifies the two orders by contraction: since [Every proper ideal of a commutative ring lies in a maximal ideal](../../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/proper-ideal-in-maximal-ideal.md), the maximal-ideal equality gives the full-spectrum equality, and the latter puts each maximal $W$-disjoint prime below a member of $\Lambda$, recovering avoidance (v1, pp. 3–4).

## Related results

- [Avoidance for a family of ideals](https://github.com/facebookresearch/atlas-lean/blob/93c65f7eb0a203c915327c7267cffb6c193484fc/graph/roadmap/RingTheory/ideals-and-constructions/localization-away-from-an-element-and-prime-avoi/avoidance-for-families-of-radical-ideals/avoidance-property.md) defines the union condition without requiring that the family consist of primes.
- [Prime absorbance for arbitrary families](https://github.com/facebookresearch/atlas-lean/blob/c2ba4544551ec3c24ad8390c332fd20dc99d222b/graph/roadmap/RingTheory/ideals-and-constructions/localization-away-from-an-element-and-prime-avoi/prime-absorbance-and-principal-opens/absorbing-prime-intersections.md) tests an intersection contained in one prime rather than an ideal contained in a union.

## Sources

- J. Chen, *Infinite prime avoidance*, *Beitr. Algebra Geom.* **62** (2021), no. 3, 587–593, DOI `10.1007/s13366-020-00507-6`, Zbl 1472.13004. Locators for [arXiv:1710.05496v1](https://arxiv.org/abs/1710.05496v1): the avoidance definition and maximal-disjoint argument on p. 1; contraction, inclusion-maximal members and downward closure on p. 3; Theorem 4(1), (3), (5) and proof on p. 4.
