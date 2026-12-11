# Comparing the strong and ordinary Oka conditions

Let $\mathcal F$ be a family of ideals of a commutative ring $R$ with identity. If $\mathcal F$ is strongly Oka, then it is Oka. If $R$ is a principal ideal ring, the converse also holds: an Oka family of ideals of $R$ is strongly Oka. Here being a principal ideal ring means that each ideal admits a single generator; no integral-domain hypothesis is imposed.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../commutative-rings/ideal.md)
- [The Oka condition for a family of ideals](oka-condition.md)
- [The strong Oka condition for a family of ideals](strong-oka-condition.md)
- [Principal ideal ring and principal ideal domain](../../factorization-domains/principal-ideal-ring.md)

## Proof depends on

- [The Oka condition for a family of ideals](oka-condition.md)
- [The strong Oka condition for a family of ideals](strong-oka-condition.md)
- [Ideal of a ring](../../commutative-rings/ideal.md)
- [Principal ideal ring and principal ideal domain](../../factorization-domains/principal-ideal-ring.md)

## Expansion

The missing proof prerequisite is the membership test for a colon by a principal ideal: $r\in(I:(a))$ if and only if $ra\in I$.

## Related results

- [Sum, intersection and product of two ideals](https://github.com/facebookresearch/atlas-lean/blob/663630daf529d73a9d8a8100d07ef7235c8b87e4/graph/roadmap/RingTheory/commutative-rings/operations-on-ideals/sum-intersection-product-of-ideals.md)
- [Colon of two ideals](https://github.com/facebookresearch/atlas-lean/blob/663630daf529d73a9d8a8100d07ef7235c8b87e4/graph/roadmap/RingTheory/commutative-rings/operations-on-ideals/colon-ideal.md)

## Sources

- T. Y. Lam and M. L. Reyes, [*A Prime Ideal Principle in Commutative Algebra*](https://www.math.uci.edu/~mreyes/oka1.pdf), *Journal of Algebra* 319 (2008), 3006–3027, §2, Proposition 2.3(1), author PDF p. 4, for both implications, using Definition 2.1, p. 3. The converse in the source is for principal ideal rings, not just principal ideal domains.
